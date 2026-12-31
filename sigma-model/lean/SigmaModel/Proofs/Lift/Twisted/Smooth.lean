module

public import SigmaModel.Proofs.Tools.History.ReverseIBP
public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import SigmaModel.Statements.Lift.Moments

/-! Smooth traces and the conditional defect for L4111–L4117. -/

public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel.LiftTwisted

open Bg Tools
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

/-- A scalar on two finite spin products that extends smoothly to the ambient space. -/
@[expose] def Smooth (F : Config G n → Config H n → ℝ) : Prop :=
  ∃ f : ((G → Amb n) × (H → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
    ∀ q V, f (ambientConfig q, ambientConfig V) = F q V

theorem Smooth.const (c : ℝ) : Smooth (G := G) (H := H) (n := n) (fun _ _ => c) :=
  ⟨fun _ => c, contDiff_const, fun _ _ => rfl⟩

theorem Smooth.add {F K : Config G n → Config H n → ℝ}
    (hF : Smooth F) (hK : Smooth K) : Smooth (fun q V => F q V + K q V) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨k, hk, ek⟩ := hK
  exact ⟨fun z => f z + k z, hf.add hk, fun q V => by simp only [ef, ek]⟩

theorem Smooth.sub {F K : Config G n → Config H n → ℝ}
    (hF : Smooth F) (hK : Smooth K) : Smooth (fun q V => F q V - K q V) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨k, hk, ek⟩ := hK
  exact ⟨fun z => f z - k z, hf.sub hk, fun q V => by simp only [ef, ek]⟩

theorem Smooth.mul {F K : Config G n → Config H n → ℝ}
    (hF : Smooth F) (hK : Smooth K) : Smooth (fun q V => F q V * K q V) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨k, hk, ek⟩ := hK
  exact ⟨fun z => f z * k z, hf.mul hk, fun q V => by simp only [ef, ek]⟩

theorem Smooth.sum {ι : Type*} [Fintype ι] {F : ι → Config G n → Config H n → ℝ}
    (hF : ∀ j, Smooth (F j)) : Smooth (fun q V => ∑ j, F j q V) := by
  choose f hf ef using hF
  exact ⟨fun z => ∑ j, f j z, ContDiff.sum fun j _ => hf j,
    fun q V => Finset.sum_congr rfl fun j _ => ef j q V⟩

theorem Smooth.continuous {F : Config G n → Config H n → ℝ} (hF : Smooth F) :
    Continuous (Function.uncurry F) := by
  obtain ⟨f, hf, ef⟩ := hF
  have he : Function.uncurry F =
      fun z => f (ambientConfig z.1, ambientConfig z.2) := funext fun z => (ef _ _).symm
  rw [he]
  exact hf.continuous.comp ((LocDerivative.ambientConfig_continuous.comp continuous_fst).prodMk
    (LocDerivative.ambientConfig_continuous.comp continuous_snd))

theorem Smooth.integrable {F : Config G n → Config H n → ℝ} (hF : Smooth F)
    (V : Config H n) (μ : Measure (Config G n)) [IsFiniteMeasure μ] :
    Integrable (fun q => F q V) μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (fun q => F q V) :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem coeff_smooth {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) (α : LiftLabel G n) :
    Smooth (fun q V => (U q V *ᵥ a) α) := by
  unfold Matrix.mulVec dotProduct
  exact Smooth.sum fun γ => Smooth.mul (smoothKernel_coeff_smooth hU α γ : Smooth _)
    (Smooth.const (a γ))

theorem jointDiv_smooth {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (a : LiftLabel H n → ℝ) {D : Config G n → Config H n → ℝ} (hD : Smooth D) :
    Smooth (liftJointDiv D U a) := by
  unfold liftJointDiv liftDiv
  apply Smooth.add
  · apply Smooth.sum
    intro α
    exact ((coeff_smooth hU a α).mul (basisDeriv_smooth_left α hD)).sub
      (basisDeriv_smooth_left α (coeff_smooth hU a α))
  · exact Smooth.sum fun α => (Smooth.const (a α)).mul (basisDeriv_smooth_right α hD)

theorem reverse_smooth (hn : 2 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k) :
    Smooth (X.liftReverseAction (n := n) g b β i) := by
  open LocDerivative in
  obtain ⟨hs, hp⟩ := ambientDensity_smooth_pos (n := n)
    X BlockKernel.proof hn g b β A i (fun k hk => hr k (by omega))
  open LocDerivative in
  obtain ⟨hs', hp'⟩ := ambientDensity_smooth_pos (n := n) X BlockKernel.proof hn g b β A
    (i + 1) hr
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := LocDerivative.partition_pos X (by omega) β
  let f := LocDerivative.ambientDensity (n := n) X g b β i
  let f' := LocDerivative.ambientDensity (n := n) X g b β (i + 1)
  let t := LocDerivative.ambientTransition (n := n) X (g i) (b i) i
  have ht := LocDerivative.ambientTransition_smooth (n := n) X BlockKernel.proof hn
    (hr i (by omega)).1 (hr i (by omega)).2 i
  have htp (p : (X.Grp (i+1) → Amb n) × (X.Grp i → Amb n)) : 0 < t p := by
    unfold t LocDerivative.ambientTransition
    exact Finset.prod_pos fun _ _ => LocDerivative.blockKernel_pos (by omega)
      (hr i (by omega)).1 _ _ _
  have hd : ContDiff ℝ (⊤ : ENat) (fun p : (X.Grp i → Amb n) × (X.Grp (i+1) → Amb n) =>
      -Real.log (f p.1 / Z) - Real.log (t (p.2, p.1)) +
        Real.log (f' p.2 / Z)) :=
    ((((hs.comp contDiff_fst).div_const Z).log
        (fun p => (div_pos (hp p.1) hZ).ne')).neg.sub
      ((ht.comp (contDiff_snd.prodMk contDiff_fst)).log
        (fun p => (htp (p.2, p.1)).ne'))).add
      (((hs'.comp contDiff_snd).div_const Z).log
        (fun p => (div_pos (hp' p.2) hZ).ne'))
  refine ⟨_, hd, fun q V => ?_⟩
  unfold TorusChain.liftReverseAction TorusChain.locAction TorusChain.locDensity
  dsimp only
  rw [show f (ambientConfig q) = X.observed g b (X.gibbs β) i q from
      LocDerivative.ambientDensity_eq X g b β i q,
    show f' (ambientConfig V) = X.observed g b (X.gibbs β) (i+1) V from
      LocDerivative.ambientDensity_eq X g b β (i+1) V]
  rw [sub_neg_eq_add]
  rfl

end
end SigmaModel.LiftTwisted

