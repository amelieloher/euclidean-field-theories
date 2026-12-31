module

public import YMFlow.M3.Proofs.Annulus.Pieces
public import YMFlow.M3.Proofs.Annulus.LineMain
public import YMFlow.M3.Proofs.Annulus.GrowthG
public import YMFlow.Lib.SUChart.SUChart05

/-!
# l.annulus, helper: the lines of the first term of (e.reduction) (B:968, B:974-976)

The cubic graph with the weight `-2χ^{⟨1⟩}` and the three lines `𝒢_R` satisfies the hypotheses `LineHyp` of
`OnePiece`: the weight is a scaled function of compact support (`bdR_psi1`) and is bounded; the line data are
`[tʲ]G̊_R + FG_j` of l.kernels (i) (`LineMain`); the frames of `𝒢_R` grow polynomially (`GrowthG`); the weight vanishes
off `R ≤ |x| ≤ 2R`, where the cutoff is one unless the offsets are large.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The weight of the first term of (e.reduction): `-2χ^{⟨1⟩}`. -/
def psi1 (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) : ℝ := -2 * chiBr χ R 1 x

lemma chiBr_at_zero (χ : ℝ → ℝ) (R : ℝ) : chiBr χ R 1 0 = 0 := by
  have : esq (0 : Dir → ℝ) = 0 := by simp [esq]
  simp [chiBr, this]

/-- `χ^{⟨1⟩}` vanishes off `R ≤ |x| ≤ 2R`. -/
lemma chiBr_supp (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (h : chiBr χ R 1 x ≠ 0) :
    R ≤ enorm4 x ∧ enorm4 x ≤ 2 * R := by
  by_contra hc
  rw [not_and_or, not_le, not_le] at hc
  apply h
  by_cases hx : x = 0
  · rw [hx]; exact chiBr_at_zero χ R
  rcases hc with hc | hc
  · exact chiBr_off hχ hR one_ne_zero (Or.inl ⟨hx, hc⟩)
  · exact chiBr_off hχ hR one_ne_zero (Or.inr hc)

lemma hasCompactSupport_psi1 (hχ : IsCutoff χ) : HasCompactSupport (psi1 χ 1) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Dir → ℝ) 2) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  have h2 : 2 * 1 < enorm4 y := by linarith [YMFlow.Lib.Poly.norm_le_enorm4 y]
  simp only [psi1, chiBr_off hχ one_pos one_ne_zero (Or.inr h2), mul_zero]

lemma cd_psi1 (hχ : IsCutoff χ) (R : ℝ) : ContDiff ℝ 3 (psi1 χ R) :=
  cd3 (contDiff_const.mul (cd_chiBr hχ.1 R 1))

lemma psi1_smul {R : ℝ} (hR : 0 < R) (x : Dir → ℝ) : psi1 χ R x = psi1 χ 1 (R⁻¹ • x) := by
  have e : x = R • (R⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  conv_lhs => rw [e]
  simp only [psi1]
  rw [chiBr_smul χ hR.ne']

lemma bdR_psi1 (hχ : IsCutoff χ) : BdR (OA (1 / 9) 9) 0 0 (psi1 χ) := by
  have := BdR.scaled (O := OA (1 / 9) 9) (cd_psi1 hχ 1) (hasCompactSupport_psi1 hχ)
    (ContinuousLinearMap.id ℝ (Dir → ℝ)) (fun R _ => isOpen_OA _ _ R)
  exact this.congr fun R hR p _ => (psi1_smul (by linarith) p).symm

lemma psi1_bound (hχ : IsCutoff χ) : ∃ K : ℝ, ∀ R, 0 < R → ∀ x, |psi1 χ R x| ≤ K := by
  obtain ⟨K, hK⟩ := (cd_psi1 hχ 1).continuous.bounded_above_of_compact_support (hasCompactSupport_psi1 hχ)
  refine ⟨K, fun R hR x => ?_⟩
  rw [psi1_smul hR x, ← Real.norm_eq_abs]
  exact hK _

/-- The lines of the first term grow polynomially. -/
lemma lineGrowth_main {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N}
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ m : ℕ, ∀ R, 2 ≤ R → LineGrowth X (fun _ _ => G R) (K * (1 + R) ^ 1) m := by
  obtain ⟨K, hK0, m, hK⟩ := growth_G h
  refine ⟨K, hK0, m, fun R hR x b e f γ β => ?_⟩
  have hl : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hP : 1 + enorm4 (midpt e) + enorm4 (midpt f) ≤ 1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f) := by
    linarith [norm_nonneg x]
  have hP0 : 0 ≤ 1 + enorm4 (midpt e) + enorm4 (midpt f) := by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt e), YMFlow.Lib.Misc.enorm4_nonneg (midpt f)]
  refine (hK R (by linarith) e f γ β).trans ?_
  rw [pow_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK0) (pow_le_pow_left₀ hP0 hP m)
    (pow_nonneg hP0 m) (mul_nonneg hK0 (by linarith))

/-- The support clause of `LineHyp` for the first term. -/
lemma supp_main (hχ : IsCutoff χ) {X : Lie N} (G : TKer N (Link ℤ) (Link ℤ)) {R : ℝ} (hR0 : 0 < R)
    (q r : Fin 3 → LieIdx N) (n : Fin 3) (w : WCfg) (hL : lineP X (psi1 χ R) (fun _ _ => G) q r n w ≠ 0) :
    ‖(pOf w).1‖ ≤ 2048 * (R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2) ∧
    (cutF χ R (pOf w) ≠ 1 → R ≤ 2048 * (vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2)) := by
  have hψ : psi1 χ R (pOf w).1 ≠ 0 := left_ne_zero_of_mul hL
  have hc : chiBr χ R 1 (pOf w).1 ≠ 0 := fun h0 => hψ (by simp only [psi1, h0, mul_zero])
  obtain ⟨h1, h2⟩ := chiBr_supp hχ hR0 hc
  have hd := vdS_nonneg w.1.1 w.2.1.1
  have hd' := vdS_nonneg w.1.2 w.2.1.2
  refine ⟨?_, fun hcut => large_of_cutF_ne hχ hR0 (by linarith) (by linarith) hcut⟩
  have := YMFlow.Lib.Poly.norm_le_enorm4 (pOf w).1
  nlinarith

/-- **The hypotheses `LineHyp` for the first term of (e.reduction)**, and the lines commute with `ad_X`. -/
theorem lineHyp_main (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N}
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S) :
    ∃ FG : FGRem N, ∃ Kψ Kg : ℝ, ∃ m : ℕ,
      LineHyp χ X (psi1 χ) (fun R _ _ => G R) (FGmain X FG) Kψ Kg m 1 2048 ∧
      (∀ R, 32 ≤ R → ∀ (_x : Dir → ℝ) (_b : Fin 3), (G R).CommColourX X) ∧
      ∀ (j : Fin 3) i i' α β, IsFundSolBound (-4) j (FG j i i' α β) := by
  choose FG FS FN hFGb _ _ hEq using h.2.1
  obtain ⟨Kψ, hKψ⟩ := psi1_bound hχ
  obtain ⟨Kg, hKg0, m, hKg⟩ := lineGrowth_main h
  refine ⟨fun j i i' α β => FG j i i' α β, Kψ, Kg, m, ⟨bdR_psi1 hχ, fun R hR => hKψ R (by linarith),
    fun i i' b γ ρ => bdT_FGmain X (fun j i i' α β => hFGb j i i' α β) i i' b γ ρ,
    fun R hR => agree_main (fun j R hR e e' α β hz => (hEq j R hR).1 e e' α β hz) hR, hKg0, fun R hR => hKg R (by linarith), by norm_num,
    fun R hR q r n w hL => supp_main hχ (G R) (by linarith) q r n w hL⟩, fun R hR _ _ => ?_,
    fun j i i' α β => hFGb j i i' α β⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hC, -⟩ := h.1 R (by linarith)
  exact YMFlow.Lib.SUChart.commColourX_of_commCentraliser hC

end YMFlow.M3.Proofs.Annulus
