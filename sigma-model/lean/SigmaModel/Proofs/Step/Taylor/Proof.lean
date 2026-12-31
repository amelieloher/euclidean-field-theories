module

public import SigmaModel.Proofs.Step.Taylor.MatchedEval
public import SigmaModel.Proofs.Step.Taylor.EnergyError
public import SigmaModel.Proofs.Step.Taylor.NominalGather
public import SigmaModel.Proofs.Step.Taylor.BallJets
public import SigmaModel.Proofs.Step.Taylor.BallTest
public import SigmaModel.Proofs.Step.Taylor.Scales
public import SigmaModel.Proofs.Step.Taylor.Budget
public import SigmaModel.Proofs.Step.Evaluation.StepEvaluation
public import SigmaModel.Proofs.Exp.LocalTerms.Geometry
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! ModelTaylor (paper L2081–L2095): the matched formal terms are the gathered
restored energy and polynomials through order five, with a sixth-order jet remainder. -/

public section

namespace SigmaModel

namespace ModelTaylorAux

open Classical Tools

private noncomputable def modelError {n : ℕ} (X : StepData) (R : Restoration ℝ n)
    (Y : Lattice) (V : Config Lattice n) : ℝ :=
  X.eps ^ 2 * ((X.formalIn n).second Y).eval (X.legs Y V 0) +
    X.eps ^ 4 * ((X.formalIn n).fourth Y).eval (X.legs Y V 0) -
    (R.nominal (X.drop n) (X.increment n)).gather Periods.plane X.M' Y
      (Periods.plane.ball X.M' Y) (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V

private theorem large_strength {X : StepData} {K S : ℝ} (hK : 1 ≤ K) (hS : 64 * K ≤ S)
    (h : X.IsLarge 108 S) : 4 * K ≤ X.b := by
  have hb := h.normal.strength
  have hg : 0 < X.eps := by unfold StepData.eps; positivity
  have hsmall : S * X.eps ≤ 1 := by
    calc
      _ ≤ S * X.big ^ 108 * X.eps := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith)
          (one_le_pow₀ h.normal.big)) hg.le
      _ ≤ _ := h.small
  have hh : S ≤ √X.b := by
    have he : X.eps * √X.b = 1 := by
      unfold StepData.eps
      exact inv_mul_cancel₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le hb)).ne'
    have hs := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg X.b)
    rwa [mul_assoc, he, mul_one, one_mul] at hs
  exact (by linarith : 4 * K ≤ S).trans
    (hh.trans (Real.sqrt_le_self_iff.mpr (Or.inr hb)))

private theorem ball_chord_budget {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    (hu : 0 ≤ X.u')
    (hv : ∀ f ∈ Periods.plane.bondsIn (Periods.plane.ball X.M' Y),
      ‖Periods.plane.diff V f‖ < 4 * X.u') :
    ∀ x ∈ Periods.plane.ball X.M' Y,
      ‖(V x : Amb n) - (V Y : Amb n)‖ ≤ 8 * X.u' * X.M' := by
  intro x hx
  have hd := (WindowTail.ball_iff Y x X.M').mp hx
  rw [FormalContraction.plane_dist_eq] at hd
  calc
    _ ≤ 4 * X.u' * stepNorm (x - Y) := ball_chord V Y x X.M' X.u' hu hx hv
    _ ≤ 4 * X.u' * (2 * euclNorm (x - Y)) :=
      mul_le_mul_of_nonneg_left (ExpLocalTerms.stepNorm_le_two _) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 8 * X.u' by positivity)]

private theorem model_compare (n : ℕ) :
    ∃ Ce Cp D : ℝ, 1 ≤ Ce ∧ 1 ≤ Cp ∧ 1056 ≤ D ∧
      ∀ (X : StepData) (K S : ℝ), 1 ≤ K → 96 ≤ S → D ≤ S → 64 * K ≤ S →
        X.IsLarge 108 S → ExactData n X → OutputBounds n X K →
        ∀ (e v : Amb n) (hf : IsFrame e v) (Y : Lattice),
          let R := X.restoration (⟨0, 0, 0⟩ : BulkPart ℝ n) hf
          Periods.plane.SmoothLe 8 X.u' Y
            (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) (modelError X R Y)
            (9 * modelConstant Ce Cp D K * X.eps ^ 6 * X.big ^ 108) := by
  obtain ⟨Ce, hCe, hEnergy⟩ := energy_error_jets
  obtain ⟨Cp, hCp, hPoly⟩ := poly_error_jets n
  obtain ⟨Dr, hDr, hRel⟩ := clipped_relative_jet n 8
  obtain ⟨Dt, hDt, hTan⟩ := clipped_tangent_jet n 8
  let D₀ := max Dr Dt
  let D := D₀ * 1056
  have hD₀ : 1 ≤ D₀ := hDr.trans (le_max_left _ _)
  have hD : 1056 ≤ D := by dsimp [D]; nlinarith
  refine ⟨Ce, Cp, D, hCe, hCp, hD, ?_⟩
  intro X K S hK hS hDS hKS hL hExact hBound e v hf Y
  let R := X.restoration (⟨0, 0, 0⟩ : BulkPart ℝ n) hf
  let I := X.formalIn n
  let α := (X.formalOut n).α
  let ζ := (X.formalOut n).ζ
  let c := K⁻¹
  let t := X.u' * (1 + 2 * (X.M' : ℝ)) ^ 8
  let B₀ := t + 8 * X.u' * X.M'
  let B := D₀ * B₀
  let A := 1056 * X.big ^ 9
  have hb := hL.normal.strength
  have hb' := zero_lt_one.trans_le hb
  have hg : 0 < X.eps := by unfold StepData.eps; positivity
  have hu := hL.ratioU.1.le.trans hL.ratioU.2.1
  have hc : 0 < c := inv_pos.mpr (zero_lt_one.trans_le hK)
  have hbig := hL.normal.big
  have hstrength := large_strength hK hKS hL
  obtain ⟨ht, htB₀, hB₀, hB₀₁⟩ := output_ballScale X (by decide : 9 ≤ 108)
    (hD.trans hDS) hL
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBbound : B ≤ D * X.eps * X.big ^ 9 := by
    calc
      _ ≤ D₀ * (1056 * X.eps * X.big ^ 9) :=
        mul_le_mul_of_nonneg_left hB₀ (zero_le_one.trans hD₀)
      _ = _ := by dsimp [D]; ring
  have hB₁ : B ≤ 1 := hBbound.trans (calc
    _ ≤ S * X.big ^ 108 * X.eps := by
      rw [mul_right_comm]
      gcongr
      norm_num
    _ ≤ 1 := hL.small)
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [one_le_pow₀ (n := 9) hbig]
  have hscale : X.eps⁻¹ * B₀ ≤ A := by
    calc
      _ ≤ X.eps⁻¹ * (1056 * X.eps * X.big ^ 9) :=
        mul_le_mul_of_nonneg_left hB₀ (by positivity)
      _ = _ := by dsimp [A]; field_simp [hg.ne']
  have hα : |α| ≤ K := by
    dsimp [α]
    linarith [hBound.scalars, abs_nonneg ((X.formalOut n).d₂),
      abs_nonneg ((X.formalOut n).d₄), abs_nonneg ((X.formalOut n).ζ)]
  have hζ : |ζ| ≤ K := by
    dsimp [ζ]
    linarith [hBound.scalars, abs_nonneg ((X.formalOut n).d₂),
      abs_nonneg ((X.formalOut n).d₄), abs_nonneg ((X.formalOut n).α)]
  obtain ⟨_, hζdiv, hΔ, _⟩ := prefactor_bounds hb (zero_le_one.trans hK) hα hζ hstrength
  have hζscale : |ζ / X.b| ≤ K * X.eps ^ 2 := by
    rw [show X.eps ^ 2 = X.b⁻¹ by unfold StepData.eps; rw [inv_pow, Real.sq_sqrt hb'.le]]
    simpa only [div_eq_mul_inv] using hζdiv
  have hroot (e f : EdgeOf Lattice) : X.O.root' e f = rootEntry R e f := hExact.root e f
  have hkernel : KernelLe (fun e f => Periods.plane.dist e.1 f.1) c (rootEntry R) K K := by
    rw [← show X.O.root' = rootEntry R from funext fun e => funext (hroot e)]
    exact hBound.kernels.small.root'
  have hMR : R.M = X.M' := rfl
  have hM : 96 ≤ (R.M : ℝ) := hS.trans hL.range.2
  have hTe : Real.exp (-c * ((R.M : ℝ) / 32)) ≤ X.eps ^ 6 := by
    rw [hMR]
    exact output_tail_fraction X (zero_lt_one.trans_le hK) (by norm_num)
      (by linarith) (by linarith) (by decide : 3 ≤ 108) hL
  have hTp : Real.exp (-c * ((R.M : ℝ) / 8)) ≤ X.eps ^ 6 := by
    rw [hMR]
    exact output_tail_fraction X (zero_lt_one.trans_le hK) (by norm_num)
      (by linarith) (by linarith) (by decide : 3 ≤ 108) hL
  have hdep : DependsOn (modelError X R Y) (Periods.plane.ball X.M' Y : Set Lattice) := by
    intro V W hVW
    have hlegs := legs_depends X Y hVW
    have hnom := nominal_depends R X rfl hMR hExact.sym hg hc.le hBound.families
      (X.drop n) (X.increment n) Y hVW
    dsimp only at hnom
    simp only [modelError, hlegs, ← hMR, hnom]
  change Periods.plane.SmoothLe 8 X.u' Y
    (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) (modelError X R Y) _
  rw [show 9 * modelConstant Ce Cp D K * X.eps ^ 6 * X.big ^ 108 =
    ((8 : ℕ) + 1 : ℝ) * (modelConstant Ce Cp D K * X.eps ^ 6 * X.big ^ 108) by
      norm_num
      ring]
  apply smoothLe_of_ball_jet (r := 8) (t := t)
    (N := modelConstant Ce Cp D K * X.eps ^ 6 * X.big ^ 108) X Y _ hdep le_rfl hu
  intro V hv
  have hch (x : Lattice) (hx : x ∈ Periods.plane.ball X.M' Y) :
      ‖(V x : Amb n) - (V Y : Amb n)‖ ≤ B₀ :=
    (ball_chord_budget X Y V hu hv x hx).trans (by dsimp [B₀]; linarith)
  have hr (x : Lattice) : JetAt 8 t (fun v => (clipped X Y v x : Amb n) - (v Y : Amb n)) V B :=
    jetAt_mono (hRel X Y V t B₀ ht (htB₀.trans hB₀₁) htB₀ hch x)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (ht.trans htB₀))
  have htan (x : Lattice) : JetAt 8 t
      (fun v => tang (v Y : Amb n) (clipped X Y v x)) V B :=
    jetAt_mono (hTan X Y V t B₀ ht (htB₀.trans hB₀₁) htB₀ hch x)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht.trans htB₀))
  obtain ⟨hErr, hN⟩ := hEnergy R X Y V t B c K hB hB₁ hc.le (zero_le_one.trans hK) hM hg rfl
    hExact.sym_nonempty hMR hExact.c₀_nonneg rfl hExact.c₀_le hroot hkernel
    hExact.energy_sym hr htan
  have hPol := hPoly R X Y V t B₀ A c K α ζ ht (htB₀.trans hB₀₁) htB₀ hA hscale hch
    hb hK hstrength hα hζ hc.le (by linarith) hMR hExact.sym hBound.families
  have heq : modelError X R Y = fun w =>
      (α + ζ / X.b) * (X.eps ^ 2 * (I.energyCoef 2).eval (originLegs X Y w) +
        X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y w) -
        R.energyRaw.gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
          (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) w) -
      ζ / X.b * (X.eps ^ 4 * (I.energyCoef 4).eval (originLegs X Y w)) +
      (matchedPoly R X Y α w - (R.polyRaw (X.b + (α + ζ / X.b))).gather Periods.plane R.M Y
        (Periods.plane.ball R.M Y) (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) w) := by
    funext w
    unfold modelError
    rw [matched_eval X R Y w hK hb' hExact hBound rfl rfl]
    change _ - (R.nominal (X.drop n) (X.increment n)).gather Periods.plane R.M Y
      (Periods.plane.ball R.M Y) (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) w = _
    rw [nominal_gather_eq]
    unfold StepData.increment
    dsimp [I, α, ζ]
    rw [show R.b = X.b by rfl]
    ring
  rw [heq]
  apply jetAt_mono (jetAt_add (jetAt_sub (jetAt_smul hErr (α + ζ / X.b))
    (jetAt_smul hN (ζ / X.b))) hPol)
  calc
    _ ≤ 2 * K * (Ce * (2 * (1 + K ^ 2)) * B ^ 6 +
          Ce * (2 * K ^ 2 * Real.exp (-c * ((R.M : ℝ) / 32))) * B ^ 2) +
        (K * X.eps ^ 2) * (Ce * (2 * (1 + K ^ 2)) * B ^ 4) +
        Cp * (K ^ 2 * X.eps ^ 6 + K * Real.exp (-c * ((R.M : ℝ) / 8))) * A ^ 12 := by gcongr
    _ ≤ _ := combined_budget (Ce := Ce) (Cp := Cp) (D := D)
      (zero_le_one.trans hCe) (zero_le_one.trans hCp) (by linarith)
      (zero_le_one.trans hK) hg.le hbig hB hB₁ hBbound (by positivity) hTe (by positivity) hTp

end ModelTaylorAux

open ModelTaylorAux in
/-- ModelTaylor, L2081–L2095. The sole open scale input is LargeStep. -/
theorem ModelTaylor.proof_of (hLarge : LargeStep.Stmt) : ModelTaylor.Stmt := by
  intro n Cl hn hCl
  obtain ⟨Ce, Cp, D, hCe, hCp, hD, hcompare⟩ := model_compare n
  have hn₂ : 2 ≤ n := by omega
  have hData := Uniformly.and hn₂ (exactData_uniform n Cl hCl)
    (output_bounds_uniform n Cl hn hCl) (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ hK hKK h => h.mono hK hKK)
  have hEval : Uniformly n Cl fun _ _ X => ∀ Y (V : Config Lattice n),
      (∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball X.M' Y),
        ‖Periods.plane.diff V e‖ < 4 * X.u') →
      ((X.formalIn n).second Y).HasEvalJets (fun v => X.legs Y v 0) 8 V ∧
        ((X.formalIn n).fourth Y).HasEvalJets (fun v => X.legs Y v 0) 8 V :=
    Uniformly.mono hn₂ (StepEvaluation.proof n Cl hn hCl)
      (fun _ _ _ _ _ h Y V hV => (h Y V hV).2.2)
  have hAll := Uniformly.and hn₂ hData hEval
    (fun _ _ _ _ _ _ _ hK hKK h => ⟨h.1, h.2.mono hK hKK⟩)
    (fun _ _ _ _ _ _ _ _ _ h => h)
  refine Uniformly.step hLarge hn hAll (fun _ => 108) (fun _ => 108)
    (fun _ K => max 96 (max D (64 * K))) (fun _ K => max 1 (9 * modelConstant Ce Cp D K))
    (fun _ _ _ => le_max_left _ _) ?_
  intro m K X hK hL hData e v hf Y
  have hS₁ : 96 ≤ max 1 (max 96 (max D (64 * K))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hS₂ : D ≤ max 1 (max 96 (max D (64 * K))) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS₃ : 64 * K ≤ max 1 (max 96 (max D (64 * K))) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hData.2 Y, ?_⟩
  obtain ⟨hs, hj⟩ := hcompare X K _ hK hS₁ hS₂ hS₃ hL hData.1.1 hData.1.2 e v hf Y
  exact ⟨hs, Tools.jetLe_mono hj (by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))⟩

end SigmaModel





