module

public import YMFlow.M3.Proofs.Annulus.CoreSplit

/-!
# l.annulus, helper: the estimate of (Core) for `R ≥ 32` (B:952-986)

`aint_split`: `∫𝔄_R` as the sum of the six integrals of its graphs; `core32`: `|redW - ∫𝔄_R| ≤ C R⁻¹(log R)³` for
`R ≥ 32` from the estimates of the graphs, given the estimate `NchiGhost` of the two ghost graphs with `𝒩^χ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)
open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

/-- The line `G̊^χ`. -/
def LGchi (χ : ℝ → ℝ) (X : Lie N) : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N := fun a d t R y => GchiCirc χ X t R a d y

/-- The continuum loop with `G̊^χ`. -/
def fG3 (χ : ℝ → ℝ) (X : Lie N) (a d : Dir) (R : ℝ) (y : Dir → ℝ) : ℝ :=
  taylorCoeff 2 (gGen (LGchi χ X) (LNc X) (LNc X) R a d y)

lemma fG3_int (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) {R : ℝ} (hR : 32 ≤ R) : Integrable (fG3 χ X a d R) := by
  have cl : CLine 2 (LGchi χ X a d) :=
    cline_of (fun t R w hR _ => GchiCirc_scale χ X t hR a d w) fun R _ _ hp => sm_GchiCirc hχ.1 X R a d hp
  refine int_of_bdR (e := -4) ((bdR_gGen (L1 := LNc X) cl (cline_Ncirc X d) (cline_Ncirc_neg X a)).of_eq (by norm_num)) hR
    fun y hy => ?_
  by_contra hc
  apply hy
  have h0 : chiBr χ R 1 y = 0 := by
    by_contra h
    have := chiBr_supp hχ (by linarith) h
    exact hc ⟨by linarith, by linarith⟩
  have e0 : gGen (LGchi χ X) (LNc X) (LNc X) R a d y = fun _ => 0 := funext fun t => by
    simp only [gGen, LGchi, GchiCirc_zero h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
  simp only [e0]
  exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun 2

lemma fG3_ident (X : Lie N) (R : ℝ) (y : Dir → ℝ) :
    Ngraph y (fun t => NcircStar X t R) (fun t => GchiCirc χ X t R) (fun t => Ncirc X t R) =
      2 * ∑ a, ∑ d, fG3 χ X a d R y := by
  simp only [fG3]
  rw [gGen_ident]
  congr 1
  funext t i y
  exact (Ncirc_neg_T X t R i y).symm

lemma psiN_ident (X : Lie N) (R : ℝ) (y : Dir → ℝ) :
    psi1 χ R y * Ngraph y (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R) =
      2 * ∑ a, ∑ d, ghostF χ X a d R y := by
  rw [← gCont_ident]
  simp only [ghostF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  ring

lemma lst_vec (A B : MatLine N) : lst 0 A B = ![A, B, B] ∧ lst 1 A B = ![B, A, B] ∧ lst 2 A B = ![B, B, A] := by
  refine ⟨funext fun k => ?_, funext fun k => ?_, funext fun k => ?_⟩ <;> fin_cases k <;> rfl

/-- **`∫𝔄_R` as the sum of the integrals of its graphs.** -/
theorem aint_split (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 32 ≤ R) :
    ∫ x, Aint χ X R x =
      (∫ x, ∑ c, Vgraph X x (linesA χ X R x c)) +
      (∫ x, Ngraph x (fun t => NchiStar χ X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R)) +
      (∫ x, Ngraph x (fun t => NcircStar X t R) (fun t => GchiCirc χ X t R) (fun t => Ncirc X t R)) +
      (∫ x, Ngraph x (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => NchiCirc χ X t R)) +
      (∫ x, psi1 χ R x * Vgraph X x ![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => Gcirc X t R]) +
      (∫ x, psi1 χ R x * Ngraph x (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R)) := by
  have i1 := var_int hLF hχ X hR
  have i2 : Integrable fun x => Ngraph x (fun t => NchiStar χ X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R) :=
    (int_graph fun a d => fN1_int hχ X a d hR).1.congr (Filter.Eventually.of_forall fun y => (fN1_ident X R y).symm)
  have i3 : Integrable fun x => Ngraph x (fun t => NcircStar X t R) (fun t => GchiCirc χ X t R)
      (fun t => Ncirc X t R) :=
    (int_graph fun a d => fG3_int hχ X a d hR).1.congr (Filter.Eventually.of_forall fun y => (fG3_ident X R y).symm)
  have i4 : Integrable fun x => Ngraph x (fun t => NcircStar X t R) (fun t => Gcirc X t R)
      (fun t => NchiCirc χ X t R) :=
    (int_graph fun a d => fN2_int hχ X a d hR).1.congr (Filter.Eventually.of_forall fun y => (fN2_ident X R y).symm)
  have i5 := main_int hLF hχ X hR
  have i6 : Integrable fun x => psi1 χ R x * Ngraph x (fun t => NcircStar X t R) (fun t => Gcirc X t R)
      (fun t => Ncirc X t R) :=
    (int_graph fun a d => ghostF_int hχ X a d hR).1.congr
      (Filter.Eventually.of_forall fun y => (psiN_ident X R y).symm)
  rw [← integral_add' i1 i2, ← integral_add' (i1.add i2) i3, ← integral_add' ((i1.add i2).add i3) i4,
    ← integral_add' (((i1.add i2).add i3).add i4) i5, ← integral_add' ((((i1.add i2).add i3).add i4).add i5) i6]
  refine integral_congr_ae (YMFlow.Lib.Taylor.ae_ne_zero.mono fun x hx => ?_)
  obtain ⟨l0, l1, l2⟩ := lst_vec (N := N) (fun t => GchiLine χ X t R x) (fun t => Gcirc X t R)
  simp only [Aint, hx, if_false, Pi.add_apply, Fin.sum_univ_three, linesA, l0, l1, l2, psi1]
  ring

/-- The estimate of the two ghost graphs with `𝒩^χ` (the open part; it needs the decay of `𝒩^χ` in `|x|`). -/
def NchiGhost (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (X : Lie N) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ConvR W0 χ G S X R →
    |(1 / 2) * ((oneLatticeG X).ghostGraph (fun _ => 1) (NchiKer W0 χ X R).labGF (M3.nOf X (S R)).labGF
        (G R).labFF 2 +
      (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (NchiKer W0 χ X R).labGF (G R).labFF 2) -
      ((∫ x, Ngraph x (fun t => NchiStar χ X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R)) +
        ∫ x, Ngraph x (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => NchiCirc χ X t R))| ≤ C * R⁻¹

/-- **(Core) for `R ≥ 32`**, given `NchiGhost`. -/
theorem core32 (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') (X : Lie N) {c A : ℝ}
    (hc : 0 < c) (hW : WgtFacts W0 X c A)
    (hMo : ∀ (δ : D3) (α : Fin 3 → LieIdx N), Mo W0 X δ α 0 = cComp (α 0) (α 1) (α 2) • mvec δ)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) {FI : FGIns N}
    (hcd : ∀ R j i i' α β, ContDiff ℝ ∞ (FI R j i i' α β)) {Cd : ℕ → ℝ} (hb : InsBd FI Cd)
    (hI : ∀ R, 32 ≤ R → InsAgree χ X FI R) (hA : ∀ R, 32 ≤ R → InsSupp χ X R) (hN : NchiGhost W0 χ G S X) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ConvR W0 χ G S X R →
      |redW W0 χ G S X R - ∫ x, Aint χ X R x| ≤ C * R⁻¹ * Real.log R ^ 3 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := cubic_main hLF hχ hc hW hMo hF
  obtain ⟨C₂, hC₂0, hC₂⟩ := ghost_main hχ W0 X G S hF
  obtain ⟨C₃, hC₃0, hC₃⟩ := unif (ι := Fin 3) (P := fun b C => ∀ R : ℝ, 32 ≤ R →
      Summable (xSummand W0 X (fun _ => 1) (fun x => lst b (Vk χ X R x) (G R)) 2) →
      |∑' p, xSummand W0 X (fun _ => 1) (fun x => lst b (Vk χ X R x) (G R)) 2 p -
        -4 * ∫ x, ∑ c, Vgraph X x (linesA χ X R x c)| ≤ C * R⁻¹ * Real.log R ^ 3)
    (fun b => cubic_var hLF hχ hc hW hMo hF hcd hb hI hA b)
    (fun _ C C' h hP R hR hs => (hP R hR hs).trans (by
      have : 0 < R := by linarith
      have : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      gcongr))
  obtain ⟨C₄, hC₄0, hC₄⟩ := dot1 hχ W0 X G S hF
  obtain ⟨C₅, hC₅0, hC₅⟩ := dot2 hχ W0 X G S hF
  obtain ⟨C₆, hC₆0, hC₆⟩ := ghost3 hχ W0 X G S hF hcd hb hI hA
  obtain ⟨C₇, hC₇0, hC₇⟩ := hN
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇, by positivity, fun R hR hcv => ?_⟩
  have hR0 : 0 < R := by linarith
  have hl : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hl3 : 1 ≤ Real.log R ^ 3 := one_le_pow₀ hl
  have hr : R⁻¹ ≤ R⁻¹ * Real.log R ^ 3 := le_mul_of_one_le_right (by positivity) hl3
  obtain ⟨h0, h1, h2, h3⟩ := hcv
  rw [red_split W0 χ G S X R ⟨h0, h1, h2, h3⟩, aint_split hLF hχ X hR]
  have hs1 : Summable (xSummand W0 X (psi1 χ R) (fun _ _ => G R) 2) := by
    refine ((h0 2).1.congr fun p => ?_).of_abs
    rw [cubicSummand_eq]
    congr 3
    funext _ k
    fin_cases k <;> rfl
  have e1 := hC₁ R hR hs1
  have e2 := hC₂ R hR (h0 2).2
  have eV : ∀ b : Fin 3, |Vb W0 χ G X R b - -4 * ∫ x, ∑ c, Vgraph X x (linesA χ X R x c)| ≤
      C₃ * R⁻¹ * Real.log R ^ 3 := by
    intro b
    refine hC₃ b R hR ?_
    fin_cases b
    · exact (var_tsum W0 X χ R 0 (G R) 2
        (((h1 2).1).congr fun p => by rw [cs0]) (((h2 2).1).congr fun p => by rw [cs0])
        (((h3 2).1).congr fun p => by rw [cs0])).1
    · exact (var_tsum W0 X χ R 1 (G R) 2
        (((h1 2).2.1).congr fun p => by rw [cs1]) (((h2 2).2.1).congr fun p => by rw [cs1])
        (((h3 2).2.1).congr fun p => by rw [cs1])).1
    · exact (var_tsum W0 X χ R 2 (G R) 2
        (((h1 2).2.2.1).congr fun p => by rw [cs2]) (((h2 2).2.2.1).congr fun p => by rw [cs2])
        (((h3 2).2.2.1).congr fun p => by rw [cs2])).1
  have e4 := hC₄ R hR (h1 2).2.2.2.1 (h2 2).2.2.2.1
  have e5 := hC₅ R hR (h1 2).2.2.2.2.1 (h2 2).2.2.2.2.1
  have e6 := hC₆ R hR (h3 2).2.2.2.2.2
  have e7 := hC₇ R hR ⟨h0, h1, h2, h3⟩
  have v0 := eV 0
  have v1 := eV 1
  have v2 := eV 2
  rw [abs_le] at e1 e2 e4 e5 e6 e7 v0 v1 v2 ⊢
  have p1 : 0 ≤ C₁ * R⁻¹ * Real.log R ^ 3 := by positivity
  have p3 : 0 ≤ C₃ * R⁻¹ * Real.log R ^ 3 := by positivity
  have q2 : C₂ * R⁻¹ ≤ C₂ * (R⁻¹ * Real.log R ^ 3) := mul_le_mul_of_nonneg_left hr hC₂0
  have q4 : C₄ * R⁻¹ ≤ C₄ * (R⁻¹ * Real.log R ^ 3) := mul_le_mul_of_nonneg_left hr hC₄0
  have q5 : C₅ * R⁻¹ ≤ C₅ * (R⁻¹ * Real.log R ^ 3) := mul_le_mul_of_nonneg_left hr hC₅0
  have q6 : C₆ * R⁻¹ ≤ C₆ * (R⁻¹ * Real.log R ^ 3) := mul_le_mul_of_nonneg_left hr hC₆0
  have q7 : C₇ * R⁻¹ ≤ C₇ * (R⁻¹ * Real.log R ^ 3) := mul_le_mul_of_nonneg_left hr hC₇0
  have ex : (C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇) * R⁻¹ * Real.log R ^ 3 =
      C₁ * R⁻¹ * Real.log R ^ 3 + C₂ * (R⁻¹ * Real.log R ^ 3) + C₃ * R⁻¹ * Real.log R ^ 3 +
        C₄ * (R⁻¹ * Real.log R ^ 3) + C₅ * (R⁻¹ * Real.log R ^ 3) + C₆ * (R⁻¹ * Real.log R ^ 3) +
        C₇ * (R⁻¹ * Real.log R ^ 3) := by ring
  rw [ex]
  have hC4' : 0 ≤ C₄ * R⁻¹ := by positivity
  have hC5' : 0 ≤ C₅ * R⁻¹ := by positivity
  constructor
  · linarith [e1.1, e2.1, e4.1, e5.1, e6.1, e7.1, v0.1, v1.1, v2.1]
  · linarith [e1.2, e2.2, e4.2, e5.2, e6.2, e7.2, v0.2, v1.2, v2.2]

end YMFlow.M3.Proofs.Annulus
