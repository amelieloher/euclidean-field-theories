module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Proofs.Obs.Window.Bounds
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-!
# Scalar covariance budgets for DensityTransferBound (L1509–L1514)

The window bounds are uniform in the free set.
-/

public section

namespace SigmaModel.DensityTransferBound

open Matrix

private theorem entry_bound {G : Type} {d C : G → G → ℝ} {a K : ℝ}
    (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) (hC : Bg.KernelBound d a C K K) (x y : G) :
    |C x y| ≤ K := by
  have hs := (hC.1 x).1
  have h := hs.le_tsum y (fun z _ => by positivity)
  rw [Real.norm_eq_abs] at h
  refine le_trans ?_ (h.trans (hC.1 x).2)
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd x y)))

/-- The window statement supplies uniform entry and quadratic bounds at a fixed precision budget. -/
theorem window_budget (K : ℝ) (hK : 1 ≤ K) :
    ∃ γ C R : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (T : Periods G) (P : G → G → ℝ) (r : ℝ),
      R ≤ r → IsWindowPrecision P T.dist K⁻¹ K K⁻¹ r →
      ∀ E : Finset G,
        (∀ x y, |windowCov P T.dist E r 0 x y| ≤ C) ∧
        ∀ f : G → ℝ, γ * ∑ x ∈ E, f x ^ 2 ≤
          ∑ x ∈ E, ∑ y ∈ E, f x * windowCov P T.dist E r 0 x y * f y := by
  classical
  obtain ⟨D, hD, hd⟩ := TorusSiteDist.proof
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨a, c, C, R, ha, hc, hC, hwin⟩ :=
    WindowBounds.proof K⁻¹ K K⁻¹ D (inv_pos.mpr hK₀) hK₀ (inv_pos.mpr hK₀) hD
  refine ⟨c, C, R, hc, hC, ?_⟩
  intro G _ _ T P r hr hP E
  obtain ⟨hrow, hquad⟩ := hwin G P T.dist r (hd G T) hr hP E
  have h := (hrow 0 le_rfl).1
  rw [add_zero, div_one] at h
  refine ⟨entry_bound (by positivity) (hd G T).nonneg h, fun f => (hquad f).1⟩


private theorem range_ge_of_large (M : ℕ) {R : ℝ}
    (hM : (100000 : ℝ) * (max R 0 + 1) ≤ M) :
    R ≤ (M / 10 ^ 5 : ℕ) := by
  have hm := Nat.div_add_mod M (10 ^ 5)
  have hmod := Nat.mod_lt M (by norm_num : 0 < 10 ^ 5)
  have hme : (100000 : ℝ) * (M / 10 ^ 5 : ℕ) + (M % 10 ^ 5 : ℕ) = M := by
    exact_mod_cast hm
  have hmod' : (M % 10 ^ 5 : ℕ) < (100000 : ℝ) := by exact_mod_cast hmod
  have hl : 100000 * R + 100000 ≤ (M : ℝ) := calc
    _ ≤ 100000 * max R 0 + 100000 := add_le_add_left
      (mul_le_mul_of_nonneg_left (le_max_left R 0) (by norm_num : (0 : ℝ) ≤ 100000)) _
    _ = 100000 * (max R 0 + 1) := by ring
    _ ≤ _ := hM
  have hu : (M : ℝ) < 100000 * (M / 10 ^ 5 : ℕ) + 100000 := by
    rw [← hme]
    exact add_lt_add_right hmod' _
  exact (lt_of_mul_lt_mul_left (lt_of_add_lt_add_right (hl.trans_lt hu))
    (by norm_num : (0 : ℝ) ≤ 100000)).le

/-- Uniformly over regular disk steps, with the scales made large enough for the
common chart cap and the scalar covariance comparison. -/
theorem covariance_scales_uniform (hP : PrecisionAt.Stmt) (hS : LargeStep.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun {_} _ {G _} _ _ _ K _ _ _ X =>
      X.toStepData.IsNormal ∧ 0 < X.eps ∧ 0 < X.u ∧ X.u ≤ X.u' ∧ X.u' ≤ 2 * X.u ∧
      1 ≤ X.p ∧ X.u ≤ 2 * (X.eps * X.p) ∧ X.u' ≤ 1 / 8 ∧
      0 ≤ 3 * X.Kc * X.u ∧ 3 * X.Kc * X.u ≤ 1 / 8 ∧
      ∀ B μ, (∀ x y, |X.covK B μ x y| ≤ K) ∧
        ∀ f : G → ℝ, K⁻¹ * ∑ x ∈ X.free B μ, f x ^ 2 ≤
          ∑ x ∈ X.free B μ, ∑ y ∈ X.free B μ, f x * X.covK B μ x y * f y := by
  classical
  obtain ⟨m, L₀, P₀, hPrec⟩ := hP n Cl hn hCl
  obtain ⟨P₁, hLarge⟩ := hS n 1 Cl hn
  refine ⟨m, max L₀ 2, max P₀ P₁, ?_⟩
  intro L hL σ a
  obtain ⟨W₀, hW₀, hPrec⟩ := hPrec L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, ?_⟩
  intro W hW
  obtain ⟨K₀, hK₀, hPrec⟩ := hPrec W hW
  refine ⟨K₀, hK₀, ?_⟩
  intro Kc hKc
  obtain ⟨K, hK, hPrec⟩ := hPrec Kc hKc
  obtain ⟨γ, C, R, hγ, hC, hwin⟩ := window_budget K hK
  let K' := max K (max C γ⁻¹)
  have hK' : 1 ≤ K' := hK.trans (le_max_left _ _)
  refine ⟨K', hK', ?_⟩
  intro P hP'
  obtain ⟨H₀, hPrec⟩ := hPrec P ((le_max_left _ _).trans hP')
  let A := max 1 (max (96 * Kc) (100000 * (max R 0 + 1)))
  obtain ⟨H₁, hLarge⟩ := hLarge P ((le_max_right _ _).trans hP') L
    ((le_max_right _ _).trans hL) A (le_max_left _ _)
  refine ⟨max H₀ H₁, ?_⟩
  intro H hH k hk X₀ hX₀
  have h := hLarge H ((le_max_right _ _).trans hH) σ a W Kc k hk X₀ hX₀
  have hP' := hPrec H ((le_max_left _ _).trans hH) k hk X₀ hX₀
  intro 𝕜 _ G G' _ _ X r δ κ hData hR
  subst X₀
  have hKc₁ : 1 ≤ Kc := hK₀.trans hKc
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  have heps : 0 < X.eps := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hAp : A * (X.eps * X.p) ≤ 1 := by
    have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
    have hz : A * (X.eps * X.p) ≤ A * X.big * X.eps := by
      rw [mul_comm X.eps, ← mul_assoc]
      gcongr
    exact hz.trans (by simpa only [pow_one] using h.small)
  have hu : A * X.u ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h.window.2 hA.le
    linarith only [hAp, hmul]
  have hAK : 96 * Kc ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hsmall : 3 * X.Kc * X.u ≤ 1 / 8 := by
    have he : X.Kc = Kc := hX₀.scaleK
    have hh := mul_le_mul_of_nonneg_right hAK h.ratioU.1.le
    rw [he]
    linarith
  have hsmall' : X.u' ≤ 1 / 8 := by
    have hh : 96 ≤ A := by linarith
    have hmul := mul_le_mul_of_nonneg_right hh h.ratioU.1.le
    linarith [h.ratioU.2.2]
  have hKc' : 1 ≤ X.Kc := hX₀.scaleK.symm ▸ hKc₁
  refine ⟨h.normal, heps, h.ratioU.1, h.ratioU.2.1, h.ratioU.2.2,
    h.one_le_p, h.window.2, hsmall',
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hKc')) h.ratioU.1.le, hsmall, ?_⟩
  intro B μ
  have hR' : R ≤ X.range := range_ge_of_large X.M
    (((le_max_right _ _).trans (le_max_right _ _)).trans h.range.1)
  obtain ⟨he, hq⟩ := hwin X.T X.prec X.range hR'
    (hP' G G' X.T X.T' hR.coarse) (X.free B μ)
  refine ⟨fun x y => (he x y).trans ((le_max_left _ _).trans (le_max_right _ _)), fun f => ?_⟩
  have hγ' : K'⁻¹ ≤ γ := by
    have h := (le_max_right C γ⁻¹).trans (le_max_right K (max C γ⁻¹))
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hγ) h
  exact (mul_le_mul_of_nonneg_right hγ' (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hq f)


/-- Enlarge the final power and upper constant after establishing a local bound.
Increasing the required period preserves the input regularity at the original constant. -/
theorem diskSteps_enlarge {n : ℕ} {Cl : StepClass}
    {Q Q' : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop}
    (h : ForDiskSteps n Cl Q) (f : ℕ → ℕ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ m K, 1 ≤ K → K ≤ F m K)
    (hh : ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G') (m : ℕ) (K : ℝ) (r : ℕ) (δ κ : ℝ),
      1 ≤ K → X.IsRegular r K δ κ true → Q m K r δ κ X → Q' (f m) (F m K) r δ κ X) :
    ForDiskSteps n Cl Q' := by
  obtain ⟨m, L₀, P₀, h⟩ := h
  refine ⟨f m, L₀, P₀, ?_⟩
  intro L hL σ a
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ a
  refine ⟨W₀, hW₀, ?_⟩
  intro W hW
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, ?_⟩
  intro Kc hKc
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨F m K, hK.trans (hF m K hK), ?_⟩
  intro P hP
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨H₀, ?_⟩
  intro H hH k hk X₀ hX₀ 𝕜 _ G G' _ _ X r δ κ hData hR
  have hReg := hR.mono (hF m K hK)
  exact hh 𝕜 G G' X m K r δ κ hK hReg (h H hH k hk X₀ hX₀ 𝕜 G G' X r δ κ hData hReg)

end SigmaModel.DensityTransferBound
