module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Exp.TransferSmooth.Positive
public import SigmaModel.Proofs.Obs.Window.Bounds
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Proofs.Exp.CentreChords.Extension
public import SigmaModel.Proofs.Exp.ReferenceWindows.Geometry
public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals

/-! # LowWindowMarginals (L2040–L2048)
Complete inverse windows identify the covariance and its centered Gaussian restrictions. -/

public section

namespace SigmaModel

namespace WindowPolynomial

open Classical
open scoped Matrix

private theorem plane_coarse (g : StepGrid) : Periods.IsCoarse g Periods.plane Periods.plane := by
  intro x
  change x = 0 ↔ ∃ Y : Lattice, Y = 0 ∧ x = g.mat *ᵥ Y
  constructor
  · intro h
    exact ⟨0, rfl, by simp [h]⟩
  · rintro ⟨Y, rfl, h⟩
    simpa using h

private theorem plane_mem (x z : Lattice) (r : ℝ) :
    z ∈ planeBall x r ↔ Periods.plane.dist x z ≤ r := by
  rw [CentreChords.mem_plane_ball, ExpReferenceWindows.plane_dist]

private theorem inv_eq_of_windows_eq {V : Type} [DecidableEq V]
    (P d : V → V → ℝ) (r : ℝ) (E E' : Finset V) (x y : V)
    (h : window d E r y = window d E' r y) :
    windowInv P d E r 0 x y = windowInv P d E' r 0 x y := by
  classical
  let entry (S : Finset V) : ℝ :=
    if hm : x ∈ S ∧ y ∈ S then
      ((Matrix.of fun a b : S => P a b + if a = b then (0 : ℝ) else 0)⁻¹
        ⟨x, hm.1⟩ ⟨y, hm.2⟩)
    else 0
  exact congrArg entry h

private theorem cov_local (P : Lattice → Lattice → ℝ) (r : ℝ) (hr : 0 ≤ r)
    {K : ℝ} (hd : IsSiteDist Periods.plane.dist K) (E : Finset Lattice) (x y : Lattice)
    (h : planeBall x (3 * r + 3) ⊆ E) :
    windowCov P Periods.plane.dist E r 0 x y =
      windowCov P Periods.plane.dist (planeBall x (3 * r + 3)) r 0 x y := by
  classical
  let C := planeBall x (3 * r + 3)
  let d := Periods.plane.dist
  by_cases hxy : d x y ≤ r
  · have hw (t : Lattice) (ht : d x t ≤ r) :
        window d E r t = window d C r t := by
      ext z
      simp only [window, Finset.mem_filter]
      by_cases hz : d z t ≤ r
      · have hzc : z ∈ C := (plane_mem _ _ _).2 (by
          have htri := hd.triangle x t z
          rw [hd.symm t z] at htri
          change d x z ≤ 3 * r + 3
          linarith)
        simp [hz, hzc, h hzc]
      · simp [hz]
    unfold windowCov
    rw [inv_eq_of_windows_eq P d r E C x y (hw y hxy),
      inv_eq_of_windows_eq P d r E C y x (hw x ((hd.self x).trans_le hr))]
  · have hyx : ¬ d y x ≤ r := by
      change ¬ Periods.plane.dist y x ≤ r
      rw [hd.symm y x]
      exact hxy
    simp [windowCov, windowInv, window, show ¬ Periods.plane.dist x y ≤ r from hxy,
      show ¬ Periods.plane.dist y x ≤ r from hyx]

private theorem plane_covariance {n : ℕ} (X₀ : StepData) (B : Finset Lattice)
    {K : ℝ} (hd : IsSiteDist Periods.plane.dist K) (x y : Lattice)
    (h : planeBall x (3 * X₀.range + 3) ⊆
      (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0, 0, 0⟩).free B ∅) :
    (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0, 0, 0⟩).covK B ∅ x y =
      (X₀.shortIn n).ops.cov x y := by
  let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
  have hp : X.prec = X₀.cutO.gram Periods.plane.step X₀.S.c₀ := by
    change (X₀.cutO.fold Periods.plane Periods.plane).gram Periods.plane.step X₀.S.c₀ = _
    rw [StepOps.fold_plane]
  change X.covK B ∅ x y = _
  have hde : (fun a b : Lattice => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Lattice) := Subsingleton.elim _ _
  have hT : X.T = Periods.plane := rfl
  have hr : X.range = X₀.range := rfl
  rw [StepOn.covK, hp, hT, hr, hde]
  simp only [StepData.shortIn, formalInput, StepOps.fold_plane, StepData.shortO]
  exact cov_local _ _ (Nat.cast_nonneg _) hd _ x y h

private theorem marginal {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B : Finset Lattice)
    (C : Lattice → Lattice → ℝ) (A : Finset (X.free B ∅))
    (hC : (X.matC B ∅).PosDef) (h : ∀ x y : A, X.covK B ∅ x.1.1 y.1.1 = C x.1.1 y.1.1) :
    MeasureTheory.Measure.map
      (fun Z : X.free B ∅ × Fin n → ℝ => fun p : A × Fin n => Z (p.1.1, p.2))
      (X.noise n B ∅) =
    Bg.gaussianCoords 0 (Matrix.kronecker (Matrix.of fun x y : A => C x.1.1 y.1.1)
      (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  classical
  let j : A × Fin n → X.free B ∅ × Fin n := fun p => (p.1.1, p.2)
  let P := Matrix.kronecker (X.matC B ∅) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hP : P.PosSemidef := (hC.kronecker Matrix.PosDef.one).posSemidef
  change (Bg.gaussianCoords 0 P).map (fun z a => z (j a)) = _
  rw [SpinContraction.centered_gaussian_marginal j P hP]
  congr 1
  ext a b
  change X.covK B ∅ a.1.1.1 b.1.1.1 * (1 : Matrix (Fin n) (Fin n) ℝ) a.2 b.2 =
    C a.1.1.1 b.1.1.1 * (1 : Matrix (Fin n) (Fin n) ℝ) a.2 b.2
  rw [h a.1 b.1]

private theorem range_large {n L k : ℕ} {H R : ℝ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (hH : Real.exp (max 1 (100000 * (max R 0 + 1))) ≤ H) :
    R ≤ (stepM n L H k / 10 ^ 5 : ℕ) := by
  have hgamma : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn))
      (Real.log_nonneg (by exact_mod_cast hL))) (by positivity)
  have hstep : H ≤ stepH n L H k := by
    unfold stepH
    linarith [mul_nonneg hgamma (Nat.cast_nonneg (α := ℝ) k)]
  have hlog : max 1 (100000 * (max R 0 + 1)) ≤ Real.log (stepH n L H k) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) (hH.trans hstep))).2
      (hH.trans hstep)
  have hM : 100000 * (max R 0 + 1) ≤ (stepM n L H k : ℝ) := by
    unfold stepM
    have hlog1 := (le_max_left (1 : ℝ) (100000 * (max R 0 + 1))).trans hlog
    have hsq : Real.log (stepH n L H k) ≤ Real.log (stepH n L H k) ^ 2 := by
      nlinarith
    exact (le_max_right _ _).trans (hlog.trans (hsq.trans (Nat.le_ceil _)))
  have hdiv : stepM n L H k ≤ (stepM n L H k / 10 ^ 5) * 100000 + 100000 := by
    have := Nat.mod_add_div (stepM n L H k) 100000
    have := Nat.mod_lt (stepM n L H k) (by decide : 0 < 100000)
    omega
  have hd : (stepM n L H k : ℝ) ≤
      (stepM n L H k / 10 ^ 5 : ℕ) * (100000 : ℝ) + 100000 := by exact_mod_cast hdiv
  linarith [le_max_left R 0]

end WindowPolynomial

open WindowPolynomial in
theorem LowWindowMarginals.proof : LowWindowMarginals.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨D, hD, hdist⟩ := TorusSiteDist.proof
  obtain ⟨m, L₀, P₀, hp⟩ := PrecisionAt.proof n Cl hn hCl
  refine ⟨m, max 1 L₀, P₀, ?_⟩
  intro L hL σ a
  obtain ⟨W₀, hW₀, hp⟩ := hp L ((le_max_right _ _).trans hL) σ a
  refine ⟨W₀, hW₀, ?_⟩
  intro W hW
  obtain ⟨K₀, hK₀, hp⟩ := hp W hW
  refine ⟨K₀, hK₀, ?_⟩
  intro Kc hKc
  obtain ⟨K, hK, hp⟩ := hp Kc hKc
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨aW, cW, CW, R, haW, hcW, hCW, hwin⟩ :=
    WindowBounds.proof K⁻¹ K K⁻¹ D (inv_pos.mpr hKpos) hKpos (inv_pos.mpr hKpos) hD
  refine ⟨K, hK, ?_⟩
  intro P hP
  obtain ⟨H₀, hp⟩ := hp P hP
  refine ⟨max H₀ (Real.exp (max 1 (100000 * (max R 0 + 1)))), ?_⟩
  intro H hH k hk X₀ hX₀
  have hr : R ≤ (X₀.range : ℝ) := by
    unfold StepData.range
    rw [hX₀.scaleM.1]
    exact range_large (by omega : 2 ≤ n) ((le_max_left _ _).trans hL)
      ((le_max_right _ _).trans hH)
  have hprec := hp H ((le_max_left _ _).trans hH) k hk X₀ hX₀
    Lattice Lattice Periods.plane Periods.plane (plane_coarse X₀.g)
  intro X B
  have heq (x y : Lattice) (hx : planeBall x (3 * X₀.range + 3) ⊆ X.free B ∅) :
      X.covK B ∅ x y = (X₀.shortIn n).ops.cov x y :=
    plane_covariance X₀ B (hdist Lattice Periods.plane) x y hx
  refine ⟨fun x y hx _ => heq x y hx, ?_⟩
  intro A hA
  have hw := @hwin Lattice (Classical.decEq Lattice) X.prec Periods.plane.dist X.range
    (hdist Lattice Periods.plane) hr hprec (X.free B ∅)
  have hC := TransferSmooth.matC_posDef X B ∅ hcW (fun f => (hw.2 f).1)
  exact marginal X B (X₀.shortIn n).ops.cov A hC
    (fun x y => heq x.1.1 y.1.1 (hA x.1 x.2))

end SigmaModel
