module

public import YMFlow.M456.Proofs.MovingMoments.Assembly

/-!
# l.movingmoments: the statement from its inputs and the three requested facts

The constant `C` is the larger of the threshold (`α ≥ max(1, j₀³⁶, 4|β_* + κ log b|, 2560κ² + 1)`, 13:262) and
the constants of the two parts at one level (`AtLevel`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

variable {N : ℕ} {ε : ℝ}

/-- **l.movingmoments from its inputs and `SmoothFact`, `Step1Fact`, `WickFact`.** -/
theorem stmt_of_facts {K : Construction N ε} (h6 : Sixth.Stmt N ε K) (hRC : RootComparisons.Stmt N ε K)
    (hLS : LinearSolution.Stmt N ε K) (hF : Filters.Stmt N ε K) (hCo : M2.Composed.Stmt N ε K)
    (hSide : Side.Stmt N ε K) (hHinv : Hinv.Stmt N ε K) (hSm : SmoothFact K) (hS1 : Step1Fact K)
    (hW : WickFact N) : MovingMoments.Stmt N ε K := by
  intro θ hθ Cx hCx
  obtain ⟨hT, h6b⟩ := h6
  obtain ⟨C₆, hC₆, h6'⟩ := h6b θ hθ Cx hCx
  obtain ⟨Cr, hCr, hRC'⟩ := hRC θ hθ Cx hCx
  obtain ⟨V₁, hV, hS1'⟩ := hS1 θ hθ Cx hCx
  obtain ⟨j₀, Cl, lam, -, hCl, hlam, hlin⟩ := exists_lin hLS hF
  set A₀ : ℝ := max (max 1 ((j₀ : ℝ) ^ 36))
    (max (4 * |K.βstar + kappa N * Real.log K.b|) (2560 * kappa N ^ 2 + 1)) with hA₀
  set C : ℝ := max A₀ (max (2 * kK₄ N C₆ Cl V₁ Cr lam)
    (2 * (Cr * (C₆ + Cr)) + 32 * kK₂ N C₆ Cl V₁ Cr lam)) with hCdef
  have h1A : 1 ≤ A₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hAC : A₀ ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le (h1A.trans hAC), fun βss => ?_⟩
  intro δ j βbar hEx β hβ M hM Fl hFl m hmM
  obtain ⟨hm, hBm⟩ := h6' βss δ j βbar hEx β hβ M hM Fl hFl m hmM
  obtain ⟨_, hRCm⟩ := hRC' βss δ j βbar hEx β hβ M hM Fl hFl m hmM
  obtain ⟨_, hS1m⟩ := hS1' βss δ j βbar hEx β hβ M hM Fl hFl m hmM
  refine ⟨hm, fun hC z Ω₀ _ P A hP hA => ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · haveI := lieIdx_isEmpty hN
    refine ⟨fun l hl r qs as => isEmptyElim (as ⟨0, by omega⟩), fun R e e' a => isEmptyElim a⟩
  have hαA : A₀ ≤ Fl.βs m := hAC.trans hC
  have h1 : 1 ≤ Fl.βs m := h1A.trans hαA
  have hj : (j₀ : ℝ) ^ 36 ≤ Fl.βs m := ((le_max_right _ _).trans (le_max_left _ _)).trans hαA
  have ha : 4 * |K.βstar + kappa N * Real.log K.b| ≤ Fl.βs m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hαA
  have hk : 2560 * kappa N ^ 2 < Fl.βs m :=
    (lt_add_one _).trans_le (((le_max_right _ _).trans (le_max_right _ _)).trans hαA)
  have d : LvlData (Fl.law m hm) (Fl.energyAt m hm) (Fl.cgm m hm) (Fl.βs m) (Cm K.params m) (Kseq K.params m)
      C₆ Cr V₁ ⌊Fl.βs m ^ theta0⌋₊
      (fun q a => LinearSolution.ftilde K j₀ m (4 * ⌊Fl.βs m ^ theta0⌋₊) q (lieBasis N a)) Cl
      (lam * ((⌊Fl.βs m ^ theta0⌋₊ : ℕ) : ℝ) ^ 4) lam :=
    { h := levelHyp_of hm hN hT hC₆ hBm hCr hRCm (hS1m h1 fun l es => (hA.2 l es).1) h1 (hSm Fl m hm) (hHinv.2 Fl m hm).2.2.1
        (fun V B => hCo.2.1 Fl m hm V B)
      hl := hlin m _ (le_floor_of_pow h1 hj)
      hV := hV
      hCl := hCl
      hlam := hlam
      hΛ := le_rfl
      hs := one_le_floor h1
      hη := floor_pow_mul_le h1
      hL := floor_lt_side hSide hN hm h1 ha hk
      hinv := inv_floor_le h1
      hfl := Nat.lt_floor_add_one _ }
  exact d.concl (le_max_left _ _ |>.trans (le_max_right _ _)) (le_max_right _ _ |>.trans (le_max_right _ _))
    z hA (hW Ω₀ _ P A _ hP hA)

end YMFlow.M456.Proofs.MovingMoments
