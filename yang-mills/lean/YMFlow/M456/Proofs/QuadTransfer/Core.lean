module

public import YMFlow.M456.Proofs.QuadTransfer.CovEst
public import YMFlow.M456.Proofs.QuadTransfer.VarEst

/-!
# l.quadtransfer: the residual of `F̃` at one level

`E_μ(∂*∂Φ_R - α(F̃ - EF̃))² ≤ E_G[(𝔣° - (𝒦𝔮)°)²] + errors` (`core`): the variance, the cross term and Bochner's formula
are replaced by the four terms of (e.gaussianenergy). `‖𝔮‖² + E_G⟨𝔮A,K𝔮A⟩ ≥ 0` follows from (e.gaussianenergy) for `t𝔮`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks)

open YMFlow YMFlow.Lib.Haar YMFlow.M456

variable {N : ℕ}

/-- A polynomial `A - 2ct + at²` which is nonnegative has `a ≥ 0`. -/
theorem lead_nonneg {A c a : ℝ} (h : ∀ t : ℝ, 0 ≤ A - 2 * (t * c) + t ^ 2 * a) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have hA : 0 ≤ A := by have := h 0; simpa using this
  have h1 : ∀ t : ℝ, 0 ≤ A + t ^ 2 * a := fun t => by
    have := h t; have := h (-t); nlinarith
  have hb : 0 < -a := by linarith
  have h2 := h1 ((A + 1) / (-a) + 1)
  have h3 : 0 ≤ (A + 1) / (-a) := by positivity
  have h4 : (A + 1) / (-a) * (-a) = A + 1 := div_mul_cancel₀ _ hb.ne'
  nlinarith [mul_nonneg h3 h3, mul_nonneg h3 hb.le, mul_nonneg (mul_nonneg h3 h3) hb.le]

/-- The quadratic form of `K` along `𝔮A`. -/
def gK (Kk : Kern) (q : LMat N) (A : Field ℤ (Lie N)) : ℝ :=
  ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
    lmatApply q A xy.1 * scalarCov Kk xy.1 xy.2 * lmatApply q A xy.2

section Positive

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {Cov Kk : Kern} {σ : ℝ}

/-- Clause (e.gaussianenergy) of x.gaussianenergy at a level. -/
def GEnergy (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N)) (Cov Kk : Kern) (σ : ℝ) : Prop :=
  ∀ q : LMat N, q.IsSymm → q.VanishesOnGrad → (∃ R : ℕ, q.SupportedIn R) →
    ∫ υ, (centredQuad (flatHess (plaqJ 0)) Cov (A υ) - centredQuad (calK Kk q) Cov (A υ)) ^ 2 ∂P =
      σ ^ 2 - 2 * ∫ υ, vecInner (lmatApply (flatHess (plaqJ 0)) (A υ)) (lmatApply q (A υ)) ∂P +
        (q.hsNorm.toReal) ^ 2 + ∫ υ, gK Kk q (A υ) ∂P

theorem lmatApply_smul (t : ℝ) (q : LMat N) (A : Field ℤ (Lie N)) (x : Link ℤ × LieIdx N) :
    lmatApply (fun x y => t * q x y) A x = t * lmatApply q A x := by
  simp only [lmatApply, mul_assoc, tsum_mul_left]

/-- `‖𝔮‖²_HS + E_G⟨𝔮A, K𝔮A⟩ ≥ 0`. -/
theorem hs_add_nonneg (hG : GEnergy P A Cov Kk σ) {q : LMat N} (h1 : q.IsSymm) (h2 : q.VanishesOnGrad) {R : ℕ}
    (h3 : q.SupportedIn R) : 0 ≤ (q.hsNorm.toReal) ^ 2 + ∫ υ, gK Kk q (A υ) ∂P := by
  refine lead_nonneg (A := σ ^ 2)
    (c := ∫ υ, vecInner (lmatApply (flatHess (plaqJ 0)) (A υ)) (lmatApply q (A υ)) ∂P) fun t => ?_
  have s3 : LMat.SupportedIn R (fun x y => t * q x y) := fun x y h =>
    h3 x y fun h0 => h (by simp only [h0, mul_zero])
  have h := hG (fun x y => t * q x y) (fun x y => by simp only [h1 x y])
    (fun φ x α' => by simp only [mul_assoc, tsum_mul_left, h2 φ x α', mul_zero]) ⟨R, s3⟩
  have e1 : ∀ υ, vecInner (lmatApply (flatHess (plaqJ 0)) (A υ)) (lmatApply (fun x y => t * q x y) (A υ)) =
      t * vecInner (lmatApply (flatHess (plaqJ 0)) (A υ)) (lmatApply q (A υ)) := fun υ => by
    simp only [vecInner, lmatApply_smul, ← tsum_mul_left]
    exact tsum_congr fun x => by ring
  have e2 : ∀ υ, gK Kk (fun x y => t * q x y) (A υ) = t ^ 2 * gK Kk q (A υ) := fun υ => by
    simp only [gK, lmatApply_smul, ← tsum_mul_left]
    exact tsum_congr fun x => by ring
  have e3 : (LMat.hsNorm (fun x y => t * q x y)).toReal ^ 2 = t ^ 2 * q.hsNorm.toReal ^ 2 := by
    rw [hsNorm_sq s3, hsNorm_sq h3]
    simp only [Finset.mul_sum, mul_pow]
  simp only [e1, e2, e3, integral_const_mul] at h
  have h0 : 0 ≤ ∫ υ, (centredQuad (flatHess (plaqJ 0)) Cov (A υ) -
      centredQuad (calK Kk fun x y => t * q x y) Cov (A υ)) ^ 2 ∂P := integral_nonneg fun υ => sq_nonneg _
  rw [h] at h0
  linarith

end Positive

/-! ### The errors -/

/-- The error of the variance. -/
def eVar (N : ℕ) (Bz E : ℝ) : ℝ :=
  (Fintype.card (LieIdx N) : ℝ) ^ 2 * E +
    Fintype.card (LieIdx N) * E * (2 * (Fintype.card (LieIdx N) * (Bz * Bz)) + Fintype.card (LieIdx N) * E)

/-- The error of the cross term. -/
def eCross (N R : ℕ) (M Bz BΓ E : ℝ) : ℝ :=
  ((Fintype.card (LieIdx N) : ℝ) * (boxLinks R).card) ^ 2 * Fintype.card (LieIdx N) *
    (M * (Bz * (4 * R * Bz) * BΓ + (boxLinks R).card * (Fintype.card (LieIdx N) * (64 * R)) * (4 * R * E)))

/-- The bound of `Γ - Γ₀`. -/
def bgam (N R : ℕ) (b : ℝ) : ℝ :=
  (boxLinks R).card * ((Fintype.card (LieIdx N) : ℝ) * (cD N R * (4 * R * b) + 16 * R * (4 * R * b)))

/-- The bound of `Γ' - Γ'₀`. -/
def bmgam (N R : ℕ) (b : ℝ) : ℝ :=
  (boxLinks R).card * ((Fintype.card (LieIdx N) : ℝ) * (cD N R * b + 4 * (4 * R * b)))

/-- The error of the moments in the Hessian term. -/
def eMom (N R : ℕ) (CK M E : ℝ) : ℝ := (bI N R).card * ((bI N R).card * (bco N R CK M * (4 * R * (4 * R) * E)))

/-- The error of `core`. -/
def eCore (N R : ℕ) (CK M Bz b bm E ia : ℝ) : ℝ :=
  eVar N Bz E + 2 * eCross N R M Bz (bmgam N R b) E +
    (bGG N R M (bgam N R b) + cCov N R M * (ia * ((bI N R).card * (4 * R * Bz)))) +
    (bHess N R CK M Bz b bm + eMom N R CK M E)

theorem bgam_nonneg {R : ℕ} {b : ℝ} (hb : 0 ≤ b) : 0 ≤ bgam N R b := by
  have := cD_nonneg N R
  unfold bgam; positivity

theorem bmgam_nonneg {R : ℕ} {b : ℝ} (hb : 0 ≤ b) : 0 ≤ bmgam N R b := by
  have := cD_nonneg N R
  unfold bmgam; positivity

theorem bHess_nonneg {R : ℕ} {CK M Bz b bm : ℝ} (hCK : 0 ≤ CK) (hM0 : 0 ≤ M) (hBz : 0 ≤ Bz) (hb : 0 ≤ b)
    (hbm : 0 ≤ bm) : 0 ≤ bHess N R CK M Bz b bm := by
  have := cD_nonneg N R
  unfold bHess kA kB; positivity

theorem bGG_nonneg {R : ℕ} {M bg : ℝ} (hM0 : 0 ≤ M) (hb : 0 ≤ bg) : 0 ≤ bGG N R M bg := by
  have := cD_nonneg N R
  unfold bGG; positivity

theorem eMom_nonneg {R : ℕ} {CK M E : ℝ} (hCK : 0 ≤ CK) (hM0 : 0 ≤ M) (hE : 0 ≤ E) : 0 ≤ eMom N R CK M E := by
  unfold eMom bco; positivity

theorem core_arith {x V α I X c3 c4 S Gc h2 G4 v1 v2 eC e1 e2 eB eM Q : ℝ}
    (h : x ≤ V - 2 * α * I + max X 0) (hX : X = c3 + c4) (t1 : V ≤ S + v1 + v2) (t2 : |α * I - Gc| ≤ eC)
    (t3 : c3 ≤ h2 + e1 + e2) (t4 : |c4 - G4| ≤ eB + eM) (hpos : 0 ≤ h2 + G4) (he : 0 ≤ e1 + e2)
    (hem : 0 ≤ eB + eM) (hQ : S - 2 * Gc + h2 + G4 ≤ Q) :
    x ≤ Q + (v1 + v2 + 2 * eC + (e1 + e2) + (eB + eM)) := by
  have h3 := (abs_le.1 t2).1
  have h4 := (abs_le.1 t4).2
  have hm : max X 0 ≤ h2 + G4 + (e1 + e2) + (eB + eM) := max_le (by linarith) (by linarith)
  linarith

/-- **The residual of `F̃` at a level.** -/
theorem core {ε : ℝ} {K : Construction N ε} (hB : _root_.YMFlow.M2.HSForm.Bochner N)
    (hS : _root_.YMFlow.M2.HSSquare.Stmt N) (hT : Sixth.TreeClaims N) (Fl : Flow K) (m : ℕ) (hm : Fl.Def m)
    (hH : HS.IsSmooth (Fl.energyAt m hm)) (hHg : GaugeInv (Fl.energyAt m hm)) [IsProbabilityMeasure (Fl.law m hm)]
    {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < ((Fl.side m : ℕ+) : ℕ)) {α : ℝ} (hα : 0 < α)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {A : Ω₀ → Field ℤ (Lie N)}
    {Cov Kk : Kern} {σ CK M Bz b bm E Q ia : ℝ} (hia : (Real.sqrt α)⁻¹ ≤ ia) (hCK : 0 ≤ CK) (hM0 : 0 ≤ M) (hBz : 0 ≤ Bz) (hb : 0 ≤ b)
    (hbm : 0 ≤ bm) (hE : 0 ≤ E)
    (hPM : PairMom (Fl.law m hm) P A α R E) (h4 : FourMom (Fl.law m hm) P A α R (plaqJ 0) E)
    (hζ : ∀ (q : Plaq ℤ) (a : LieIdx N), PlaqWithin (InCube 0 R) q → LpLe (Fl.law m hm) 6 (zv α R q a) Bz)
    (hRD : ∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox R e' → PlaqWithin (InCube 0 R) q →
      LpLe (Fl.law m hm) 3 (fun U => ‖lieGrad (Fpxi (0 : Pt (Torus (Fl.side m))) R (plaqAt 0 q) (lieBasis N a))
        (rootedField 0 R U) (linkAt 0 e') - curlTest q e' • lieBasis N a‖) b)
    (hRM : ∀ e e' : Link ℤ, InBox R e → InBox R e' →
      LpLe (Fl.law m hm) 2 (mErr (Fl.energyAt m hm) α R Kk e e') bm)
    (hKk : ∀ e e', |Kk e e'| ≤ CK)
    {mR : LMat N} (hms : mR.IsSymm) (hmS : mR.SupportedIn R) (hmc : mR.ConjInv) (hmM : ∀ x y, |mR x y| ≤ M)
    (hσ : ∫ υ, centredQuad (flatHess (plaqJ 0)) Cov (A υ) ^ 2 ∂P = σ ^ 2) (hG : GEnergy P A Cov Kk σ)
    (hQ : ∫ υ, (centredQuad (flatHess (plaqJ 0)) Cov (A υ) -
      centredQuad (calK Kk (W0conj mR)) Cov (A υ)) ^ 2 ∂P ≤ Q) :
    ∃ g : Field (Torus (Fl.side m)) (SU N) → ℝ,
      IsDivergence (Fl.law m hm) (gradField (Phi (Fl.side m) R mR)) g ∧
      ∫ U, (g U - α * (ftil (Fl.side m) R (plaqJ 0) U -
        ∫ V, ftil (Fl.side m) R (plaqJ 0) V ∂(Fl.law m hm))) ^ 2 ∂(Fl.law m hm) ≤
        Q + eCore N R CK M Bz b bm E ia := by
  have hL2 : 2 * R < ((Fl.side m : ℕ+) : ℕ) := by omega
  have hp := plaqWithin_p0 hR
  have hbg := bgam_nonneg (N := N) (R := R) hb
  have hbG := bmgam_nonneg (N := N) (R := R) hb
  have hΦ := isSmooth_Phi (N := N) hL2 mR
  obtain ⟨g, hg, -, hres⟩ := residual_bound hB hS Fl m hm hH hΦ α (isSmooth_ftil (N := N) hL2 hp)
  refine ⟨g, hg, hres.trans ?_⟩
  -- the four terms
  have t1 := var_ftil_le hα.le hE hBz hp hPM h4 hζ Cov
  have t2 := (close_cross hT hL2 hα.le hBz hbG hE hPM hζ (fun q a x hq hx => LpLe.mono_bound
    (lpLe_mgram_sub hT hR hL hb hq a hx hRD) (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, bmgam])))
    hp hms hmS hmM).2.2
  have t3 := integral_cov_le hL2 hms hα hM0 hmM hbg hBz (fun x x' hx hx' => LpLe.mono_bound
    (lpLe_gram_sub hT hR hL hb hx hx' hRD) (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, bgam]))) hζ
  have hbH := bHess_nonneg (N := N) (R := R) hCK hM0 hBz hb hbm
  have t4 := (close_hflat hT hE hPM (Kk := Kk) (m := mR) hCK hKk hM0 hmM).of_lpLe hbH
    (lpLe_hess_sub hT hR hL hms hmc hM0 hmM hH hHg hα hCK hKk hBz hb hbm hζ hRD hRM)
  have e4 : ∫ ω, hflat R Kk mR (fun y => gw R y.1 y.2 (A ω)) ∂P = ∫ υ, gK Kk (W0conj mR) (A υ) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => (tsum_qKq' hT hmS Kk (A ω)).symm)
  have t4' := t4.2.2
  rw [e4] at t4'
  -- positivity and the Gaussian identity
  have hsup := W0conj_supportedIn hT hmS
  have hsy := W0conj_isSymm hmS hms
  have hva := W0conj_vanishesOnGrad hT hmS
  have hpos := hs_add_nonneg hG hsy hva hsup
  have hid := hG (W0conj mR) hsy hva ⟨R, hsup⟩
  rw [hid] at hQ
  rw [hσ] at t1
  rw [mmgg0_eq hT hmS] at t3
  have hia0 : 0 ≤ ia := le_trans (by positivity) hia
  have hcov := add_nonneg (bGG_nonneg (N := N) (R := R) hM0 hbg) (mul_nonneg (cCov_nonneg N R hM0)
    (mul_nonneg hia0
    (by positivity : (0 : ℝ) ≤ (bI N R).card * (4 * R * Bz))))
  have hmom := eMom_nonneg (N := N) (R := R) hCK hM0 hE
  have eB : ∫ U, bochnerInt (Fl.energyAt m hm) (gradField (Phi (Fl.side m) R mR)) U ∂(Fl.law m hm) =
      ∫ U, (_root_.YMFlow.M2.HSForm.covDerivSq (gradField (Phi (Fl.side m) R mR)) U +
        (N : ℝ) ^ 2 / 2 * HS.vNormSq (gradField (Phi (Fl.side m) R mR) U)) ∂(Fl.law m hm) +
      ∫ U, HS.vHess (Fl.energyAt m hm) U (gradField (Phi (Fl.side m) R mR) U) ∂(Fl.law m hm) := by
    rw [← integral_add t3.1 t4.1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [bochnerInt]; ring)
  rw [integral_const_mul] at t2
  have t3' := t3.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hia
    (by positivity : (0 : ℝ) ≤ (bI N R).card * (4 * R * Bz))) (cCov_nonneg N R hM0)) _)
  exact core_arith le_rfl eB t1 t2 t3' t4' hpos hcov (add_nonneg hbH hmom) hQ

end YMFlow.M456.Proofs.QuadTransfer
