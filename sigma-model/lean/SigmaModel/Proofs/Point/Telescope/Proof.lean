module

public import SigmaModel.Proofs.Point.Telescope.Pair
public import SigmaModel.Proofs.Point.Telescope.Local

/-! PointAdjointTelescope, e.point.weak (L7543–L7557).
The one-step reverse adjoint is summed and then projected to the microscopic configuration. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PointTelescope

open Bg
noncomputable section

variable {X : TorusChain} {n J L : ℕ} [NeZero L]
variable {S : HistoryData X n J} (P : LiftData (L := L) S)

abbrev HistoryData.ν (S : HistoryData X n J) := X.locMarginal (n := n) S.g S.b S.β 0

theorem hat_integrable (S : HistoryData X n J) {W : X.LocHistory J n → ℝ}
    (hW : Integrable W S.μ) : Integrable (X.liftHat S.g S.b W) S.ν :=
  (Tools.liftHat_integrable X S.g S.b S.C (by have := S.hn; omega) S.β S.regular W hW).2.1

theorem real_identity (f : X.LocHistory J n → ℝ)
    (hf : X.IsLocFuture P.i f) (hfi : Integrable f S.μ)
    (hw : ∀ᵐ q ∂S.μ, SpinWeakDivergence (pointInputLaw X S.g S.b S.β P.i q)
      (fun v x => liftGenerator (P.A (Function.update q (P.level P.i le_rfl) v)) x (v x))
      (fun v => f (Function.update q (P.level P.i le_rfl) v)))
    (G : LocalFun (X.Grp 0) n) (C : ℂ →L[ℝ] ℝ) :
    let E := X.pointLiftErrors S.g S.b S.β P.D P.i P.hi P.A
    let V := X.pointLifted S.g S.b (fun h => X.pointLiftedArray P.D h 0 P.i (Nat.zero_le _)) P.A
    (∫ q, X.liftHat S.g S.b f q * C (G.val q) ∂S.ν) =
      (∫ q, ∑ x, ∑ j, V q x j * C (G.grad q x j) ∂S.ν) -
        ∫ q, X.liftHat S.g S.b E q * C (G.val q) ∂S.ν := by
  intro E V
  have hV (q : Config (X.Grp 0) n) (x : X.Grp 0) (j : Fin n) :
      V q x j = X.liftHat S.g S.b (microscopicComponent P x j) q :=
    (hat_microscopic_eq P x j q).symm
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F := C ∘ Penalty.extendLocal G
  have hF : ContDiff ℝ (⊤ : ENat) F := C.contDiff.comp (Penalty.extendLocal_smooth G)
  let T := TestFamily.ofTest S F hF
  have hT : T.test 0 = F := TestFamily.ofTest_zero S F hF
  have hval (q : X.LocHistory J n) : T.value 0 (Nat.zero_le _) q = C (G.val (q 0)) := by
    unfold TestFamily.value
    rw [hT]
    exact congrArg C (Penalty.extendLocal_val G (q 0))
  have hp (q : X.LocHistory J n) : pairing P T 0 (Nat.zero_le _) q =
      ∑ x, ∑ j, microscopicComponent P x j q * C (G.grad (q 0) x j) := by
    unfold pairing
    rw [hT]
    have he : (fun q : Config (X.Grp 0) n => F (ambientConfig q)) =
        fun q => C (G.val q) := funext fun q => congrArg C (Penalty.extendLocal_val G q)
    rw [he]
    exact local_pairing G (q 0) (P.coeff 0 q) C
  have h := history_identity P T f hf hfi hw
  simp_rw [hval, hp, errorSum_eq P] at h
  rw [hat_pair S f hf.1 hfi _ (continuous_valueComponent G C),
    hat_pair S E (errorSum_measurable P) (errorSum_integrable P) _
      (continuous_valueComponent G C)]
  have hgrad (x : X.Grp 0) (j : Fin n) :
      (∫ q, V q x j * C (G.grad q x j) ∂S.ν) =
        ∫ q, microscopicComponent P x j q * C (G.grad (q 0) x j) ∂S.μ := by
    simp_rw [hV]
    exact hat_pair S _ (microscopicComponent_measurable P x j)
      (microscopicComponent_integrable P x j) _ (continuous_gradComponent G x j C)
  have hI (x : X.Grp 0) (j : Fin n) :
      Integrable (fun q => V q x j * C (G.grad q x j)) S.ν := by
    simp_rw [hV]
    exact integrable_mul_continuous (hat_integrable S (microscopicComponent_integrable P x j))
      (continuous_gradComponent G x j C)
  have hI' (x : X.Grp 0) (j : Fin n) :
      Integrable (fun q : X.LocHistory J n =>
        microscopicComponent P x j q * C (G.grad (q 0) x j)) S.μ :=
    integrable_mul_continuous (microscopicComponent_integrable P x j)
      ((continuous_gradComponent G x j C).comp (continuous_apply 0))
  rw [integral_finsetSum Finset.univ (fun x _ => integrable_finsetSum _ fun j _ => hI x j)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hI _ j), hgrad]
  rw [integral_finsetSum Finset.univ (fun x _ => integrable_finsetSum _ fun j _ => hI' x j)] at h
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hI' _ j)] at h
  exact h

private theorem integrable_complex_mul {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {g : Ω → ℂ} (hf : Integrable f μ) (hg : Continuous g) :
    Integrable (fun q => (f q : ℂ) * g q) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (Complex.ofRealCLM.integrable_comp hf).mul_bdd hg.measurable.aestronglyMeasurable
    (ae_of_all _ fun q => hC q trivial)

theorem complex_identity (f : X.LocHistory J n → ℝ)
    (hf : X.IsLocFuture P.i f) (hfi : Integrable f S.μ)
    (hw : ∀ᵐ q ∂S.μ, SpinWeakDivergence (pointInputLaw X S.g S.b S.β P.i q)
      (fun v x => liftGenerator (P.A (Function.update q (P.level P.i le_rfl) v)) x (v x))
      (fun v => f (Function.update q (P.level P.i le_rfl) v)))
    (G : LocalFun (X.Grp 0) n) :
    let E := X.pointLiftErrors S.g S.b S.β P.D P.i P.hi P.A
    let V := X.pointLifted S.g S.b (fun h => X.pointLiftedArray P.D h 0 P.i (Nat.zero_le _)) P.A
    (∫ q, (X.liftHat S.g S.b f q : ℂ) * G.val q ∂S.ν) =
      (∫ q, ∑ x, ∑ j, (V q x j : ℂ) * G.grad q x j ∂S.ν) -
        ∫ q, (X.liftHat S.g S.b E q : ℂ) * G.val q ∂S.ν := by
  intro E V
  have hV (q : Config (X.Grp 0) n) (x : X.Grp 0) (j : Fin n) :
      V q x j = X.liftHat S.g S.b (microscopicComponent P x j) q :=
    (hat_microscopic_eq P x j q).symm
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h₁ : Integrable (fun q => (X.liftHat S.g S.b f q : ℂ) * G.val q) S.ν :=
    integrable_complex_mul (hat_integrable S hfi) (ModelClosable.continuous_val G)
  have h₂ : Integrable (fun q => (X.liftHat S.g S.b E q : ℂ) * G.val q) S.ν :=
    integrable_complex_mul (hat_integrable S (errorSum_integrable P))
      (ModelClosable.continuous_val G)
  have h₃ (x : X.Grp 0) (j : Fin n) :
      Integrable (fun q => (V q x j : ℂ) * G.grad q x j) S.ν := by
    simp_rw [hV]
    exact integrable_complex_mul (hat_integrable S (microscopicComponent_integrable P x j))
      ((PiLp.continuous_apply 2 _ j).comp (ModelClosable.continuous_grad G x))
  have h₄ : Integrable (fun q => ∑ x, ∑ j, (V q x j : ℂ) * G.grad q x j) S.ν :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun j _ => h₃ x j
  apply Complex.ext
  · rw [Complex.sub_re]
    change Complex.reCLM (∫ q, (X.liftHat S.g S.b f q : ℂ) * G.val q ∂S.ν) =
      Complex.reCLM (∫ q, ∑ x, ∑ j, (V q x j : ℂ) * G.grad q x j ∂S.ν) -
        Complex.reCLM (∫ q, (X.liftHat S.g S.b E q : ℂ) * G.val q ∂S.ν)
    rw [← Complex.reCLM.integral_comp_comm h₁, ← Complex.reCLM.integral_comp_comm h₄,
      ← Complex.reCLM.integral_comp_comm h₂]
    simp only [map_sum]
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using real_identity P f hf hfi hw G Complex.reCLM
  · rw [Complex.sub_im]
    change Complex.imCLM (∫ q, (X.liftHat S.g S.b f q : ℂ) * G.val q ∂S.ν) =
      Complex.imCLM (∫ q, ∑ x, ∑ j, (V q x j : ℂ) * G.grad q x j ∂S.ν) -
        Complex.imCLM (∫ q, (X.liftHat S.g S.b E q : ℂ) * G.val q ∂S.ν)
    rw [← Complex.imCLM.integral_comp_comm h₁, ← Complex.imCLM.integral_comp_comm h₄,
      ← Complex.imCLM.integral_comp_comm h₂]
    simp only [map_sum]
    simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using real_identity P f hf hfi hw G Complex.imCLM

end
end SigmaModel.PointTelescope

namespace SigmaModel

open PointTelescope in
theorem PointAdjointTelescope.proof : PointAdjointTelescope.Stmt := by
  intro n L _ hn T _ hT g C b β hβ X J i hi hc hr D A f μ E hs ha hf hA hfi hE hw ν V G
  let S : HistoryData X n J := ⟨g,b,β,C,hn,hc,hr⟩
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g C b β J X hc hr).1
  let P : LiftData (L := L) S :=
    ⟨i,hi,D,A,ha,hA.integrable (by norm_num), fun k hk =>
      Classical.choice (kernelCOne_nonempty (hs k hk))⟩
  have h := complex_identity P f hf (hfi.integrable (by norm_num)) hw G
  have he : X.locMarginal (n := n) g b β 0 = ν :=
    MobMeanProof.locMarginal_zero_rect (t := T) (w := T) (by omega) g b β
  rw [← he]
  exact h

end SigmaModel

