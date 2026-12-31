module

public import YMFlow.M3.Proofs.Annulus.GLat

/-!
# l.annulus, helper: the main ghost graph against its integral (B:976-986)

`ghost_main`: `|½·ghostGraph(ψ₁, 𝒩_R, 𝒩_R, 𝒢_R) - ½Σ_{a,d,b',b}∫ψ₁[t²]gCont_{ad}| ≤ C R⁻¹` for `R ≥ 32`, given the
absolute convergence of the ghost graph (l.reduction).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ} {χ : ℝ → ℝ}

lemma psi1_supp (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {y : Dir → ℝ} (h : psi1 χ R y ≠ 0) :
    R ≤ enorm4 y ∧ enorm4 y ≤ 2 * R :=
  chiBr_supp hχ hR fun h0 => h (by simp only [psi1, h0, mul_zero])

lemma ghostF_supp (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) {R : ℝ} (hR : 0 < R) {y : Dir → ℝ}
    (h : ghostF χ X a d R y ≠ 0) : R ≤ enorm4 y ∧ enorm4 y ≤ 2 * R :=
  psi1_supp hχ hR (left_ne_zero_of_mul h)

lemma isClosed_ann (a b : ℝ) : IsClosed {y : Dir → ℝ | a ≤ enorm4 y ∧ enorm4 y ≤ b} := by
  have hc : Continuous (enorm4 : (Dir → ℝ) → ℝ) := by
    unfold enorm4 esq; fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

/-- **The lattice sum of the ghost integrand.** -/
lemma ghost_lat (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ c : Dir → ℝ,
      |∑' v : Pt ℤ, ghostF χ X a d R (ptR v + c) - ∫ y, ghostF χ X a d R y| ≤ C * R⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := bdR_ghostF hχ X a d
  refine ⟨4 * (5 ^ 4 * C), by positivity, fun R hR c => ?_⟩
  have hR0 : 0 < R := by linarith
  have hts : tsupport (ghostF χ X a d R) ⊆ OA (1 / 8) 8 R := by
    refine (closure_minimal (fun y hy => ghostF_supp hχ X a d hR0 hy) (isClosed_ann R (2 * R))).trans ?_
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨hcd, hb⟩ := (hC R hR).global (by positivity) hts
  have hsupp : ∀ y : Dir → ℝ, 2 * R < ‖y‖ → ghostF χ X a d R y = 0 := fun y hy => by
    by_contra h
    have := (ghostF_supp hχ X a d hR0 h).2
    linarith [YMFlow.Lib.Poly.norm_le_enorm4 y]
  have key := latSum_fun hcd (by linarith) hsupp (fun y => hb y 3 le_rfl) c
  refine key.trans ?_
  have e : C * (R ^ (-4 : ℤ) * Real.log R ^ 0) * R⁻¹ ^ 3 = C * (R ^ 7)⁻¹ := by
    rw [pow_zero, mul_one, zpow_neg, zpow_ofNat, inv_pow, mul_assoc, ← mul_inv, ← pow_add]
  rw [e]
  have h5 : (2 * (2 * R) + 3) ^ 4 ≤ (5 * R) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc 4 * ((2 * (2 * R) + 3) ^ 4 * (C * (R ^ 7)⁻¹)) ≤ 4 * ((5 * R) ^ 4 * (C * (R ^ 7)⁻¹)) := by gcongr
    _ = 4 * (5 ^ 4 * C) * R⁻¹ * (R ^ 2)⁻¹ := by field_simp
    _ ≤ 4 * (5 ^ 4 * C) * R⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    _ = 4 * (5 ^ 4 * C) * R⁻¹ := mul_one _

lemma midpt_sep (a d : Dir) (v : Pt ℤ) :
    midpt ((0 : Pt ℤ), a) - midpt (v, d) = ptR (-v) + (midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d)) := by
  funext k
  simp only [midpt, ptR, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Int.cast_neg,
    Pi.zero_apply, Int.cast_zero]
  ring

/-- The lattice sum over `v` of the ghost integrand at the separations `m_i - m_j`. -/
lemma ghost_lat_v (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      |∑' v : Pt ℤ, ghostF χ X a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) - ∫ y, ghostF χ X a d R y| ≤ C * R⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := ghost_lat hχ X a d
  refine ⟨C, hC0, fun R hR => ?_⟩
  have e : ∑' v : Pt ℤ, ghostF χ X a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) =
      ∑' v : Pt ℤ, ghostF χ X a d R (ptR v + (midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d))) := by
    rw [show (fun v : Pt ℤ => ghostF χ X a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d))) =
        fun v => ghostF χ X a d R (ptR (-v) + (midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d))) from
      funext fun v => by rw [midpt_sep]]
    exact (Equiv.neg (Pt ℤ)).tsum_eq (fun v => ghostF χ X a d R (ptR v + (midpt ((0 : Pt ℤ), a) -
      midpt ((0 : Pt ℤ), d))))
  rw [e]
  exact hC R hR _

/-- **The lattice loops against the continuum loops**, summed over `v`. -/
lemma ghost_v (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (X : Lie N)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool),
      |∑' v : Pt ℤ, psi1 χ R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) *
          tT (gLoop X (M3.nOf X (S R)) (M3.nOf X (S R)) (G R) a d b' b v) 2 -
        ∑' v : Pt ℤ, ghostF χ X a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d))| ≤ C * R⁻¹ := by
  obtain ⟨Cp, hCp0, hCp⟩ := gmain_pt W0 X G S hF
  obtain ⟨Kψ, hKψ⟩ := psi1_bound hχ
  have hK0 : 0 ≤ Kψ := (abs_nonneg _).trans (hKψ 32 (by norm_num) 0)
  refine ⟨625 * Kψ * Cp, by positivity, fun R hR a d b' b => ?_⟩
  have hR0 : 0 < R := by linarith
  set c := midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d)
  set Bx := box (2 * R) (-c)
  set A : Pt ℤ → ℝ := fun v => psi1 χ R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) *
    tT (gLoop X (M3.nOf X (S R)) (M3.nOf X (S R)) (G R) a d b' b v) 2
  set B : Pt ℤ → ℝ := fun v => ghostF χ X a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  have hz : ∀ v : Pt ℤ, psi1 χ R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≠ 0 → v ∈ Bx := fun v hv => by
    have h2 := (psi1_supp hχ hR0 hv).2
    refine mem_box.2 fun k => ?_
    have hk : |(midpt ((0 : Pt ℤ), a) - midpt (v, d)) k| ≤ 2 * R :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ k)).trans
        ((YMFlow.Lib.Poly.norm_le_enorm4 _).trans h2)
    rw [midpt_sep] at hk
    have : (ptR (-v) + c) k = -((v k : ℝ) + (-c) k) := by
      simp only [ptR, Pi.add_apply, Pi.neg_apply, Int.cast_neg]; ring
    rwa [this, abs_neg] at hk
  have hA : ∀ v ∉ Bx, A v = 0 := fun v hv => by
    by_contra h; exact hv (hz v (left_ne_zero_of_mul h))
  have hB : ∀ v ∉ Bx, B v = 0 := fun v hv => by
    by_contra h; exact hv (hz v (left_ne_zero_of_mul h))
  rw [tsum_eq_sum hA, tsum_eq_sum hB, ← Finset.sum_sub_distrib]
  have hpt : ∀ v ∈ Bx, |A v - B v| ≤ Kψ * (Cp * (R ^ 5)⁻¹) := fun v _ => by
    simp only [A, B, ghostF]
    rw [← mul_sub, abs_mul]
    by_cases h0 : psi1 χ R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    · have hs := psi1_supp hχ hR0 h0
      exact mul_le_mul (hKψ R (by linarith) _) (hCp R hR a d b' b v (by linarith) (by linarith)) (abs_nonneg _) hK0
  have hcard : (Bx.card : ℝ) ≤ 625 * R ^ 4 := by
    refine (card_box (by linarith) _).trans ?_
    have : (2 * (2 * R) + 1) ^ 4 ≤ (5 * R) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    linarith [show (5 * R) ^ 4 = 625 * R ^ 4 by ring]
  calc |∑ v ∈ Bx, (A v - B v)| ≤ ∑ v ∈ Bx, |A v - B v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ Bx, Kψ * (Cp * (R ^ 5)⁻¹) := Finset.sum_le_sum hpt
    _ = Bx.card * (Kψ * (Cp * (R ^ 5)⁻¹)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 625 * R ^ 4 * (Kψ * (Cp * (R ^ 5)⁻¹)) := by gcongr
    _ = 625 * Kψ * Cp * R⁻¹ := by field_simp

end YMFlow.M3.Proofs.Annulus
