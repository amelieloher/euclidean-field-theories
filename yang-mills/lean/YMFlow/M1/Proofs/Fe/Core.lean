module

public import YMFlow.M1.Proofs.Fe.Final

public section

namespace YMFlow.M1.Fe

open YMFlow MvPolynomial MeasureTheory

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
  {jm : Link (Torus Lf) → Link (Torus Lc) → ℝ} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {K : ℕ → ℝ} {CJ : ℝ}

/-- The conclusions of Statement 6.13 about `f_{[e]}` for one free link `e`, abstractly. -/
theorem fe_link (hG : GData (N := N) (b := b) jm Γ K CJ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) {d : ℕ} (hd : f.totalDegree ≤ d) {ν : ℝ} (hν : 0 < ν)
    (dist : LocalVar b Lc Lf N → ℕ) (hloc : LocalSum dist ν f) (e : Link (Torus Lf))
    (he : ¬ inTreeT b e) (r : ℕ) (hr : ∀ a : LieIdx N, dist (Sum.inl (⟨e, he⟩, a)) = r) :
    (∀ a : LieIdx N, ∃ q : MvPolynomial (LocalVar b Lc Lf N) ℝ, ∀ A B,
        inner ℝ (lieBasis N a) (interpG jm Γ f e A B) = localEval q A B) ∧
      Measurable (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
        interpG jm Γ f e p.1 p.2) ∧
      (∀ B, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => interpG jm Γ f e A B)) ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
        (∀ e, ‖A e‖ ≤ R) → (∀ f, ‖B f‖ ≤ R) →
        ‖interpG jm Γ f e A B‖ ≤ ((Fintype.card (LieIdx N) : ℝ) ^ 2 * (d : ℝ) ^ 2 * M0 K CJ d) *
            R ^ d * Real.exp (-(ν * r)) ∧
        ∀ e' : Link (Torus Lf), ¬ inTreeT b e' →
          DifferentiableAt ℝ (fun X : Lie N => interpG jm Γ f e (A + atLink e' X) B) 0 ∧
          ‖fderiv ℝ (fun X : Lie N => interpG jm Γ f e (A + atLink e' X) B) 0‖ ≤
            ((Fintype.card (LieIdx N) : ℝ) ^ 2 * (d : ℝ) ^ 2 * M0 K CJ d) * R ^ d *
              Real.exp (-(ν * r)) := by
  have hν0 : 0 ≤ ν := hν.le
  refine ⟨fun a => interp_poly jm Γ hG.zok f e he a, ?_, fun B => ?_, fun {R} hR A B hA hB => ?_⟩
  · exact (interp_continuous hG f e he).measurable
  · exact interp_contDiff hG f e he _ B
  · have hR0 : (0 : ℝ) ≤ R := by linarith
    have hCJ := hG.CJ0
    have hMb1 : ∀ c, 0 ≤ c → c ≤ (2 + CJ) * R → Mb K d c R ≤ M0 K CJ d * R ^ d := fun c h0 h1 =>
      Mb_le K hG.K0 hCJ d hR h0 h1 hR0 le_rfl
    have hexp : 0 ≤ Real.exp (-(ν * r)) := (Real.exp_pos _).le
    have hcd : (Fintype.card (LieIdx N) : ℝ) ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 := by
      have : Fintype.card (LieIdx N) ≤ Fintype.card (LieIdx N) ^ 2 := Nat.le_self_pow two_ne_zero _
      exact_mod_cast this
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero _
      exact_mod_cast this
    have hM0 : 0 ≤ M0 K CJ d * R ^ d := by
      have := Mb_ge_one K hG.K0 (c := R + CJ * R) (β := R) (by positivity) hR0 d
      exact le_trans (by linarith) (hMb1 (R + CJ * R) (by positivity) (by nlinarith))
    refine ⟨?_, fun e' he' => ?_⟩
    · have h1 := interp_norm_le hG f hd hν0 dist hloc e he r hr hR0 A B hA hB
      refine h1.trans ?_
      have h2 := hMb1 (R + CJ * R) (by positivity) (by nlinarith)
      calc (Fintype.card (LieIdx N) : ℝ) * (d * Real.exp (-(ν * r))) * Mb K d (R + CJ * R) R
          ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * Real.exp (-(ν * r))) *
              (M0 K CJ d * R ^ d) := by
            refine mul_le_mul (mul_le_mul hcd (mul_le_mul_of_nonneg_right hdd hexp)
              (by positivity) (by positivity)) h2 (le_trans zero_le_one
              (Mb_ge_one K hG.K0 (by positivity) hR0 d)) (by positivity)
        _ = _ := by ring
    · obtain ⟨hdf, hfd⟩ := interp_fderiv hG f hd hν0 dist hloc e he r hr e' he' hR0 A B hA hB
      refine ⟨hdf, hfd.trans ?_⟩
      have h2 := hMb1 (R + CJ * R + 1) (by positivity) (by nlinarith)
      calc (Fintype.card (LieIdx N) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * Real.exp (-(ν * r))) *
            Mb K d (R + CJ * R + 1) R
          ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * Real.exp (-(ν * r))) *
              (M0 K CJ d * R ^ d) := by
            refine mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring

theorem fe_zexp (hG : GData (N := N) (b := b) jm Γ K CJ)
    (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) {d : ℕ} (hd : f.totalDegree ≤ d) {ν : ℝ} (hν : 0 < ν)
    (dist : LocalVar b Lc Lf N → ℕ) (hloc : LocalSum dist ν f) (B : Field (Torus Lc) (Lie N))
    {r : ℝ} (hr : 0 ≤ r) (hB : ∀ f, ‖B f‖ ≤ r) :
    |∫ x, localEval f (JF jm B + fieldOfCoord x) B
        ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ))| ≤
      M0 K CJ d * (1 + r) ^ d := by
  refine (zexp_le hG f hd hν.le dist hloc hr B hB).trans ?_
  have hCJ := hG.CJ0
  exact Mb_le K hG.K0 hCJ d (by linarith) (by positivity) (by nlinarith) hr (by linarith)

theorem rpow_scale_le {L D : ℝ} (hL : 1 ≤ L) (d : ℕ) :
    (2 * L ^ (2 * D + 7)) ^ d ≤ 2 ^ d * L ^ ((2 * D + 8) * (d : ℝ)) := by
  have hL0 : 0 ≤ L := by linarith
  rw [mul_pow, ← Real.rpow_mul_natCast hL0]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity)
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

theorem one_le_two_mul_rpow {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ 2 * D + 7) :
    1 ≤ 2 * L ^ (2 * D + 7) := by
  have := Real.one_le_rpow hL hD
  linarith

end YMFlow.M1.Fe
