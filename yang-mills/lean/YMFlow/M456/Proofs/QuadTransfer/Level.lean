module

public import YMFlow.M456.Proofs.QuadTransfer.Final

/-!
# l.quadtransfer: the estimate (e.dualresidual) at one level

`core` with the errors `O(α^{-θ₀})`, `α = β_m`, and the passage from `F̃` to `F = ρ(U(p))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar YMFlow.M456

variable {N : ℕ}

/-- `α^{-1/2} ≤ α^{-θ₀}`. -/
theorem half_le_theta {α : ℝ} (hα : 1 ≤ α) : α ^ (-(1 / 2 : ℝ)) ≤ α ^ (-theta0) :=
  Real.rpow_le_rpow_of_exponent_le hα (by norm_num [theta0])

theorem sqrt_inv_le_theta {α : ℝ} (hα : 1 ≤ α) : (Real.sqrt α)⁻¹ ≤ α ^ (-theta0) := by
  have h := half_le_theta hα
  rwa [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow] at h

theorem sq_mul_six_le {α : ℝ} (hα : 1 ≤ α) : α ^ 2 * (α ^ (-(1 / 2 : ℝ))) ^ 6 ≤ α ^ (-theta0) := by
  have h0 : 0 < α := by linarith
  have e : α ^ 2 * (α ^ (-(1 / 2 : ℝ))) ^ 6 = α ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast (α ^ (-(1 / 2 : ℝ))) 6, ← Real.rpow_mul h0.le, ← Real.rpow_natCast α 2,
      ← Real.rpow_add h0]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hα (by norm_num [theta0])

/-- **(e.dualresidual) at a level**, with explicit errors. -/
theorem level {ε : ℝ} {K : Construction N ε} (hB : _root_.YMFlow.M2.HSForm.Bochner N)
    (hS : _root_.YMFlow.M2.HSSquare.Stmt N) (hT : Sixth.TreeClaims N) (Fl : Flow K) (m : ℕ) (hm : Fl.Def m)
    (hHg : GaugeInv (Fl.energyAt m hm)) {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < ((Fl.side m : ℕ+) : ℕ))
    (hα : 1 ≤ Fl.βs m)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {A : Ω₀ → Field ℤ (Lie N)}
    {Cov Kk : Kern} {σ CK M C6 b E Cρ Q : ℝ} (hCK : 0 ≤ CK) (hM0 : 0 ≤ M) (hC6 : 0 ≤ C6) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (hCρ : 0 ≤ Cρ) (hρ : ∀ V : SU N, |rhoErr V| ≤ Cρ * absSU V ^ 3)
    (hPM : PairMom (Fl.law m hm) P A (Fl.βs m) R (E * Fl.βs m ^ (-theta0)))
    (h4 : FourMom (Fl.law m hm) P A (Fl.βs m) R (plaqJ 0) (E * Fl.βs m ^ (-theta0)))
    (hBd : Sixth.Bounds Fl m hm C6)
    (hRD : ∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox R e' → PlaqWithin (InCube 0 R) q →
      LpLe (Fl.law m hm) 3 (fun U => ‖lieGrad (Fpxi (0 : Pt (Torus (Fl.side m))) R (plaqAt 0 q) (lieBasis N a))
        (rootedField 0 R U) (linkAt 0 e') - curlTest q e' • lieBasis N a‖) (b * Fl.βs m ^ (-(1 / 2 : ℝ))))
    (hRM : ∀ e e' : Link ℤ, InBox R e → InBox R e' →
      LpLe (Fl.law m hm) 2 (mErr (Fl.energyAt m hm) (Fl.βs m) R Kk e e') (b * Fl.βs m ^ (-(1 / 2 : ℝ))))
    (hKk : ∀ e e', |Kk e e'| ≤ CK)
    {mR : LMat N} (hms : mR.IsSymm) (hmS : mR.SupportedIn R) (hmc : mR.ConjInv) (hmM : ∀ x y, |mR x y| ≤ M)
    (hσ : ∫ υ, centredQuad (flatHess (plaqJ 0)) Cov (A υ) ^ 2 ∂P = σ ^ 2) (hG : GEnergy P A Cov Kk σ)
    (hQ : ∫ υ, (centredQuad (flatHess (plaqJ 0)) Cov (A υ) -
      centredQuad (calK Kk (W0conj mR)) Cov (A υ)) ^ 2 ∂P ≤ Q) :
    ∃ g : Field (Torus (Fl.side m)) (SU N) → ℝ,
      IsDivergence (Fl.law m hm) (gradField (Phi (Fl.side m) R mR)) g ∧
      ∫ U, (g U - Fl.βs m * (plaqRho U - ∫ V, plaqRho V ∂(Fl.law m hm))) ^ 2 ∂(Fl.law m hm) ≤
        2 * (Q + Fl.βs m ^ (-theta0) * eCore N R CK M C6 b b E 1) +
          2 * (Cρ ^ 2 * C6 ^ 6 * Fl.βs m ^ (-theta0)) := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
  have hα0 : 0 < Fl.βs m := by linarith
  have hs0 : 0 ≤ Fl.βs m ^ (-theta0) := (Real.rpow_pos_of_pos hα0 _).le
  have hs1 : Fl.βs m ^ (-theta0) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hα (by norm_num [theta0])
  have hbs := mul_le_mul_of_nonneg_left (half_le_theta hα) hb
  have hL2 : 2 * R < ((Fl.side m : ℕ+) : ℕ) := by omega
  obtain ⟨g, hg, h⟩ := core hB hS hT Fl m hm (isSmooth_energyAt Fl m hm) hHg hR hL hα0 (sqrt_inv_le_theta hα)
    hCK hM0 hC6 (mul_nonneg hb hs0) (mul_nonneg hb hs0) (mul_nonneg hE hs0) hPM h4
    (fun q a hq => lpLe_zv hL2 hq a ((hBd.2 0 R hR hL).2 q hq))
    (fun e' q a he hq => LpLe.mono_bound (hRD e' q a he hq) hbs)
    (fun e e' he he' => LpLe.mono_bound (hRM e e' he he') hbs) hKk hms hmS hmc hmM hσ hG hQ
  refine ⟨g, hg, ?_⟩
  have cF := YMFlow.Lib.Haar.IsSmooth.continuous (isSmooth_plaqRho (N := N) (Fl.side m))
  have cG := YMFlow.Lib.Haar.IsSmooth.continuous (isSmooth_ftil (N := N) hL2 (plaqWithin_p0 hR))
  have mF : MemLp (plaqRho : Field (Torus (Fl.side m)) (SU N) → ℝ) 2 (Fl.law m hm) :=
    cF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mG : MemLp (ftil (N := N) (Fl.side m) R (plaqJ 0)) 2 (Fl.law m hm) :=
    cG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd := integral_rho_sub_sq (R := R) hCρ (mul_nonneg hC6 (Real.rpow_nonneg hα0.le _)) hρ
    (hBd.1 (plaq0 (Fl.side m))) (cF.sub cG).aestronglyMeasurable
  have hz : Fl.βs m ^ 2 * ∫ U, (plaqRho U - ftil (Fl.side m) R (plaqJ 0) U) ^ 2 ∂(Fl.law m hm) ≤
      Cρ ^ 2 * C6 ^ 6 * Fl.βs m ^ (-theta0) := by
    refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
    have := mul_le_mul_of_nonneg_left (sq_mul_six_le hα) (by positivity : 0 ≤ Cρ ^ 2 * C6 ^ 6)
    refine le_trans (le_of_eq ?_) this
    ring
  have hy := h.trans (add_le_add_right (eCore_smul hs0 hs1) Q)
  exact (residual_swap hg.2.1 mF mG (Fl.βs m)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hy zero_le_two) (mul_le_mul_of_nonneg_left hz zero_le_two))

end YMFlow.M456.Proofs.QuadTransfer
