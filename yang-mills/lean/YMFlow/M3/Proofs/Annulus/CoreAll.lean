module

public import YMFlow.M3.Proofs.Annulus.SmallLines
public import YMFlow.M3.Proofs.Annulus.SmallGhost2
public import YMFlow.M3.Proofs.Annulus.AintScale
public import YMFlow.M3.Proofs.Annulus.Core32
public import YMFlow.M3.Proofs.Annulus.Assemble
public import YMFlow.M3.Proofs.Annulus.CubicMain

/-!
# l.annulus, helper: the estimate for one unit vector (`Core`) for every `R ≥ 2`

For `2 ≤ R ≤ 32` the lattice term `redW` is bounded (`small_red`) and the continuum term does not depend on `R`
(`integral_Aint_eq`); for `R ≥ 32` it is `core32` with `nchi_ghost`. The data come from l.insert and l.vertex
(`core_all`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

/-- **`redW` is bounded for `2 ≤ R ≤ 32`.** -/
theorem small_red (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N}
    (hX : ‖X‖ ≤ 1) {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W0 X c A) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) {FI : FGIns N} {Cd : ℕ → ℝ} (hb : InsBd FI Cd)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN) {Cd' : ℕ → ℝ}
    (hbN : InsBdN FN Cd') {Cs : ℕ → ℝ} (hs : InsNs W0 χ X Cs) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 → InsAgree χ X FI R → InsSupp χ X R → ConvR W0 χ G S X R →
      |redW W0 χ G S X R| ≤ C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := small_cubic_main (χ := χ) hLF hχ hc hW hF
  obtain ⟨C₂, hC₂0, hC₂⟩ := small_main hχ W0 hX G S hF
  obtain ⟨C₃, hC₃0, hC₃⟩ := small_vb hLF hχ hc hW hF hb
  obtain ⟨C₄, hC₄0, hC₄⟩ := small_dot hχ W0 hX G S hF
  obtain ⟨C₅, hC₅0, hC₅⟩ := small_nchi1 hχ W0 hX G S hF hN hbN hs
  obtain ⟨C₆, hC₆0, hC₆⟩ := small_nchi2 hχ W0 hX G S hF hN hbN hs
  obtain ⟨C₇, hC₇0, hC₇⟩ := small_g3 hχ W0 hX G S hF hb
  refine ⟨C₁ + C₂ + 3 * C₃ + 4 * C₄ + C₅ + C₆ + C₇, by positivity, fun R hR hR' hI hA hcv => ?_⟩
  rw [red_split W0 χ G S X R hcv]
  obtain ⟨h0, h1, h2, h3⟩ := hcv
  have e1 := hC₁ R hR hR'
  have e2 := hC₂ R hR hR' (h0 2).2
  have v0 := hC₃ R hR hR' hI hA 0
  have v1 := hC₃ R hR hR' hI hA 1
  have v2 := hC₃ R hR hR' hI hA 2
  obtain ⟨d1, d2, d3, d4⟩ := hC₄ R hR hR'
  have e4 := d1 (h1 2).2.2.2.1
  have e5 := d2 (h2 2).2.2.2.1
  have e6 := d3 (h1 2).2.2.2.2.1
  have e7 := d4 (h2 2).2.2.2.2.1
  have e8 := hC₅ R hR hR' (h3 2).2.2.2.1
  have e9 := hC₆ R hR hR' (h3 2).2.2.2.2.1
  have e10 := hC₇ R hR hR' hI hA (h3 2).2.2.2.2.2
  rw [abs_le] at e1 e2 v0 v1 v2 e4 e5 e6 e7 e8 e9 e10 ⊢
  constructor
  · linarith [e1.1, e2.1, v0.1, v1.1, v2.1, e4.1, e5.1, e6.1, e7.1, e8.1, e9.1, e10.1,
      e1.2, e2.2, v0.2, v1.2, v2.2, e4.2, e5.2, e6.2, e7.2, e8.2, e9.2, e10.2]
  · linarith [e1.1, e2.1, v0.1, v1.1, v2.1, e4.1, e5.1, e6.1, e7.1, e8.1, e9.1, e10.1,
      e1.2, e2.2, v0.2, v1.2, v2.2, e4.2, e5.2, e6.2, e7.2, e8.2, e9.2, e10.2]

lemma inv_log_lb {R : ℝ} (hR : 2 ≤ R) (hR' : R ≤ 32) :
    Real.log 2 ^ 3 / 32 ≤ R⁻¹ * Real.log R ^ 3 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have h3 : Real.log 2 ^ 3 ≤ Real.log R ^ 3 := pow_le_pow_left₀ l2.le lR 3
  have hR0 : 0 < R := by linarith
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul (inv_anti₀ hR0 hR') h3 (by positivity) (by positivity)

/-- **The estimate for one unit vector** (`Core`) from l.insert, l.vertex and x.lineframe. -/
theorem core_all {ε : ℝ} {K : Construction N ε} (hI : M3.Insert.Stmt N ε K) (hV : M3.Vertex.Stmt N ε K)
    (hLF : M3.LineFrame.Stmt N) : Core N ε K := by
  intro q hq Fd χ hχ G S X hX hF
  obtain ⟨c, A, hc, hWX⟩ := wgt_setup hV (by omega) Fd
  obtain ⟨hW, hMo⟩ := hWX X hX
  obtain ⟨Cd, Cs, hIX⟩ := hI q (by omega) Fd χ hχ
  obtain ⟨FG, FN, hAg, hNg, hcdG, hcdN, hbd, hsm, hsupp⟩ := hIX X hX
  have hX1 : ‖X‖ ≤ 1 := hX.le
  have hb : InsBd FG Cd := fun m R hR j i i' α β x => (hbd m R hR j i i' α β x).1
  have hbN : InsBdN FN Cd := fun m R hR j i' α β x => (hbd m R hR j 0 i' α β x).2
  have hs : InsNs (Fd.Winf 0).toLocalTerms χ X Cs := fun k R hR j x e' α β h => (hsm k R hR j).2 x e' α β h
  obtain ⟨C₁, hC₁0, hC₁⟩ := core32 hLF hχ (Fd.Winf 0).toLocalTerms X hc hW hMo G S hF hcdG hb
    (fun R hR => hAg R (by linarith)) (fun R hR => hsupp R (by linarith))
    (nchi_ghost hχ (Fd.Winf 0).toLocalTerms hX1 G S hF hNg hcdN hbN hs)
  obtain ⟨C₂, hC₂0, hC₂⟩ := small_red hLF hχ (Fd.Winf 0).toLocalTerms hX1 hc hW G S hF hb hNg hbN hs
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set I₁ := ∫ x, Aint χ X 1 x
  refine ⟨C₁ + (C₂ + |I₁|) * (32 / Real.log 2 ^ 3), fun R hR hcv => ?_⟩
  have hR0 : 0 < R := by linarith
  have hlog : 0 ≤ R⁻¹ * Real.log R ^ 3 := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R); positivity
  have hK0 : 0 ≤ (C₂ + |I₁|) * (32 / Real.log 2 ^ 3) := by positivity
  rw [redF_eq]
  by_cases h32 : 32 ≤ R
  · refine (hC₁ R h32 hcv).trans ?_
    have : (C₁ + (C₂ + |I₁|) * (32 / Real.log 2 ^ 3)) * R⁻¹ * Real.log R ^ 3 =
        C₁ * R⁻¹ * Real.log R ^ 3 + (C₂ + |I₁|) * (32 / Real.log 2 ^ 3) * (R⁻¹ * Real.log R ^ 3) := by ring
    rw [this]
    have := mul_nonneg hK0 hlog
    linarith
  · have hR' : R ≤ 32 := by linarith
    have e1 := hC₂ R hR hR' (hAg R hR) (hsupp R hR) hcv
    rw [integral_Aint_eq χ X hR0]
    have e2 := abs_sub (redW (Fd.Winf 0).toLocalTerms χ G S X R) I₁
    have hlb := inv_log_lb hR hR'
    have e3 : C₂ + |I₁| ≤ (C₂ + |I₁|) * (32 / Real.log 2 ^ 3) * (R⁻¹ * Real.log R ^ 3) := by
      have : (C₂ + |I₁|) * (32 / Real.log 2 ^ 3) * (Real.log 2 ^ 3 / 32) = C₂ + |I₁| := by
        field_simp
      calc C₂ + |I₁| = (C₂ + |I₁|) * (32 / Real.log 2 ^ 3) * (Real.log 2 ^ 3 / 32) := this.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlb hK0
    have e4 : 0 ≤ C₁ * R⁻¹ * Real.log R ^ 3 := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R); positivity
    have : (C₁ + (C₂ + |I₁|) * (32 / Real.log 2 ^ 3)) * R⁻¹ * Real.log R ^ 3 =
        C₁ * R⁻¹ * Real.log R ^ 3 + (C₂ + |I₁|) * (32 / Real.log 2 ^ 3) * (R⁻¹ * Real.log R ^ 3) := by ring
    rw [this]
    linarith

end YMFlow.M3.Proofs.Annulus
