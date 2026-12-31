module

public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import SigmaModel.Proofs.Lift.Gluing.JointDiv
public import SigmaModel.Proofs.Lift.UncutEquivariance.Action
public import SigmaModel.Proofs.Loc.ActionDerivative.Action

/-! Smoothness and linearity of the joint divergence at L4064.
The action extensions adapt Lift/Growth/Action.lean and
Lift/UncutEquivariance/Action.lean in this repository. -/

public section

open scoped Matrix
namespace SigmaModel.LiftErrorApproxProof

open Bg Tools

theorem marginal_action_extension {n : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (i : ℕ)
    (hsteps : ∀ k < i, (g k).IsRegular A ∧ 0 < b k) :
    ∃ F : (X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) F ∧
      ∀ q : Config (X.Grp i) n, F (ambientConfig q) = X.locAction g b β i q := by
  obtain ⟨hs, hp⟩ := LocDerivative.ambientDensity_smooth_pos (n := n) X BlockKernel.proof
    (by omega) g b β A i hsteps
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := LocDerivative.partition_pos X (by omega) β
  refine ⟨fun v => -Real.log (LocDerivative.ambientDensity X g b β i v / Z), ?_, ?_⟩
  · exact ((hs.div_const Z).log fun v => (div_pos (hp v) hZ).ne').neg
  · intro q
    simp only [LocDerivative.ambientDensity_eq, TorusChain.locAction,
      TorusChain.locDensity, Z]

theorem local_action_extension {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ}
    (hform : IsForm F D.form) (hcoef : CoefBound (D.rules.poly D.level) σpoly Bpoly)
    (hrem : ContDiff ℝ (⊤ : ENat) D.remainder)
    (hs : 3 ≤ 1 + Real.log D.strength) (hb : 1 ≤ D.strength)
    {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) :
    ∃ f : (G → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q : Config G n, f (ambientConfig q) = spinActionFold T D.localAction q := by
  let σ := 1 + Real.log D.strength
  let M := SpinSmoothing.ambientMainPatch (n := n) D.rules D.level σ D.strength D.form
  let P (x : G) (p : G → Amb n) (y : spinActionPatch σ 0) :=
    p (T.proj (T.lift x + y.val))
  let f (p : G → Amb n) := ∑ x, (M (P x p) + D.remainder (P x p))
  have hcoef' : CoefBound (D.rules.poly D.level) σpoly (max 1 Bpoly) := by
    intro j hj
    exact ⟨(hcoef j hj).1, fun s => ((hcoef j hj).2 s).trans (le_max_right _ _)⟩
  obtain ⟨C, _, h⟩ := SpinSmoothing.ambientMainPatch_jets n 0
  have hM := (h D.rules D.level σ D.strength D.form F σpoly (max 1 Bpoly)
    (by dsimp [σ]; linarith) hb (by positivity) hcoef' hform).1
  refine ⟨f, ?_, ?_⟩
  · apply ContDiff.sum
    intro x _
    exact (hM.comp (contDiff_pi.mpr fun _ => by fun_prop)).add
      (hrem.comp (contDiff_pi.mpr fun _ => by fun_prop))
  · intro q
    unfold f spinActionFold
    apply Finset.sum_congr rfl
    intro x _
    change M (P x (ambientConfig q)) + D.remainder (P x (ambientConfig q)) =
      spinActionMain D.rules D.level σ D.strength D.form (T.lift x) (q ∘ T.proj) +
        D.remainder (P x (ambientConfig q))
    have he : M (P x (ambientConfig q)) =
        spinActionMain D.rules D.level σ D.strength D.form (T.lift x) (q ∘ T.proj) :=
      LiftUncut.main_patch_at T D.rules D.level hs D.strength hform (T.lift x) q
    rw [he]

open Classical in
theorem jointDiv_measurable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    {U : LiftKernel X Y n} (hU : LiftSmoothKernel U)
    {F : Config X n → Config Y n → ℝ}
    (hF : ∃ f : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q V, f (ambientConfig q, ambientConfig V) = F q V)
    (α : LiftLabel Y n) :
    Measurable (fun p : Config X n × Config Y n => liftJointDiv F U (Pi.single α 1) p.1 p.2) := by
  classical
  have hl (x : LiftLabel X n) := basisDeriv_smooth_left x hF
  have hr := basisDeriv_smooth_right α hF
  have hd (x : LiftLabel X n) :=
    basisDeriv_smooth_left x (smoothKernel_coeff_smooth hU x α)
  choose l hl el using hl
  choose d hd ed using hd
  obtain ⟨r, hr, er⟩ := hr
  have hm : Measurable (fun p : Config X n × Config Y n =>
      (ambientConfig p.1, ambientConfig p.2)) := by
    exact (LocDerivative.ambientConfig_continuous.comp continuous_fst |>.prodMk
      (LocDerivative.ambientConfig_continuous.comp continuous_snd)).measurable
  simp_rw [LiftGluingTools.jointDiv_single, ← el, ← ed, ← er]
  exact (Finset.measurable_sum _ fun x _ =>
    ((smoothKernel_coeff_measurable hU x α).mul ((hl x).continuous.measurable.comp hm)).sub
      ((hd x).continuous.measurable.comp hm)).add (hr.continuous.measurable.comp hm)

theorem basis_sub {X : Type*} [Fintype X] {n : ℕ} (x : LiftLabel X n)
    (q : Config X n) {f g : (X → Amb n) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    liftBasisDeriv x (fun q => f (ambientConfig q) - g (ambientConfig q)) q =
      liftBasisDeriv x (fun q => f (ambientConfig q)) q -
        liftBasisDeriv x (fun q => g (ambientConfig q)) q := by
  classical
  rw [show (fun q : Config X n => f (ambientConfig q) - g (ambientConfig q)) =
    (fun q => (f - g) (ambientConfig q)) from rfl,
    liftBasisDeriv_eq_rotDeriv x (hf.sub hg),
    liftBasisDeriv_eq_rotDeriv x hf, liftBasisDeriv_eq_rotDeriv x hg]
  unfold rotDeriv
  rw [fderiv_sub hf.differentiableAt hg.differentiableAt]
  rfl

open Classical in
theorem jointDiv_input_difference {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (α : LiftLabel Y n)
    (D₀ D₁ : Config X n → Config Y n → ℝ) (f : Config X n → ℝ)
    (hD : ∀ q V, D₀ q V - D₁ q V = f q)
    (q : Config X n) (V : Config Y n)
    (h₀ : ∃ F : (X → Amb n) → ℝ, Differentiable ℝ F ∧
      ∀ q, F (ambientConfig q) = D₀ q V)
    (h₁ : ∃ F : (X → Amb n) → ℝ, Differentiable ℝ F ∧
      ∀ q, F (ambientConfig q) = D₁ q V) :
    liftJointDiv D₀ U (Pi.single α 1) q V -
      liftJointDiv D₁ U (Pi.single α 1) q V =
        ∑ x, U q V x α * liftBasisDeriv x f q := by
  obtain ⟨F, hF, eF⟩ := h₀
  obtain ⟨G, hG, eG⟩ := h₁
  have he (x : LiftLabel X n) :
      liftBasisDeriv x (fun q => D₀ q V) q - liftBasisDeriv x (fun q => D₁ q V) q =
        liftBasisDeriv x f q := by
    have hh := basis_sub x q hF hG
    simp_rw [eF, eG, hD] at hh
    exact hh.symm
  have ho : liftBasisDeriv α (D₀ q) V = liftBasisDeriv α (D₁ q) V := by
    apply LiftGluingTools.basisDeriv_congr (c := f q)
    filter_upwards [] with t
    linarith [hD q (LocScore.siteCurve α.1 (planeGenerator α.2) V t)]
  rw [LiftGluingTools.jointDiv_single, LiftGluingTools.jointDiv_single, ho]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← he x]
  ring

open Classical in
theorem jointDiv_sub_output {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (α : LiftLabel Y n)
    (D : Config X n → Config Y n → ℝ) (f : Config Y n → ℝ)
    (q : Config X n) (V : Config Y n)
    (hD : ∃ F : (Y → Amb n) → ℝ, Differentiable ℝ F ∧
      ∀ v, F (ambientConfig v) = D q v)
    (hf : ∃ F : (Y → Amb n) → ℝ, Differentiable ℝ F ∧
      ∀ v, F (ambientConfig v) = f v) :
    liftJointDiv (fun q V => D q V - f V) U (Pi.single α 1) q V =
      liftJointDiv D U (Pi.single α 1) q V - liftBasisDeriv α f V := by
  obtain ⟨F, hF, eF⟩ := hD
  obtain ⟨G, hG, eG⟩ := hf
  have hi (x : LiftLabel X n) :
      liftBasisDeriv x (fun q => D q V - f V) q = liftBasisDeriv x (fun q => D q V) q := by
    apply LiftGluingTools.basisDeriv_congr (c := -f V)
    filter_upwards [] with t
    ring
  have ho := basis_sub α V hF hG
  simp_rw [eF, eG] at ho
  rw [LiftGluingTools.jointDiv_single, LiftGluingTools.jointDiv_single]
  simp_rw [hi, ho]
  ring

end SigmaModel.LiftErrorApproxProof
