module

public import SigmaModel.Proofs.Bg.Sphere.Parts.IntegrationByParts
public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
public import SigmaModel.Proofs.Loc.History.Density
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import SigmaModel.Proofs.Obs.Law.BlockKernel

/-! Rotation integration by parts for the reverse history density (L3856–L3862,
L4307–L4325). Use the one-site identity at fixed output with a multiplier evaluated
on the future; the negative log density is `TorusChain.liftReverseAction`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Tools

open Bg

/-- A smooth ambient representative of the negative log of a conditional density at fixed output. -/
theorem reverseAction_smooth {n : ℕ} (hn : 2 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k)
    (V : Config (X.Grp (i + 1)) n) :
    ∃ D : (X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) D ∧
      ∀ q, D (ambientConfig q) = X.liftReverseAction g b β i q V := by
  open LocDerivative in
  obtain ⟨hs, hp⟩ := ambientDensity_smooth_pos (n := n)
    X BlockKernel.proof hn g b β A i (fun k hk => hr k (by omega))
  let f := ambientDensity (n := n) X g b β i
  let Z := periodPartition (X.per 0).proj n β
  let t := fun p : X.Grp i → Amb n =>
    ambientTransition X (g i) (b i) i (ambientConfig V, p)
  have hZ : 0 < Z := LocDerivative.partition_pos X (by omega) β
  have hf : ContDiff ℝ (⊤ : ENat) (fun p => -Real.log (f p / Z)) :=
    ((hs.div_const Z).log (fun p => (div_pos (hp p) hZ).ne')).neg
  have ht : ContDiff ℝ (⊤ : ENat) t :=
    (LocDerivative.ambientTransition_smooth X BlockKernel.proof hn
      (hr i (by omega)).1 (hr i (by omega)).2 i).comp (contDiff_const.prodMk contDiff_id)
  have htp (p : X.Grp i → Amb n) : 0 < t p := by
    unfold t LocDerivative.ambientTransition
    exact Finset.prod_pos fun _ _ => LocDerivative.blockKernel_pos (by omega)
      (hr i (by omega)).1 _ _ _
  refine ⟨fun p => -Real.log (f p / Z) - Real.log (t p) - X.locAction g b β (i + 1) V,
    (hf.sub (ht.log fun p => (htp p).ne')).sub contDiff_const, ?_⟩
  intro q
  unfold TorusChain.liftReverseAction TorusChain.locAction TorusChain.locDensity
  dsimp only
  rw [show f (ambientConfig q) = X.observed g b (X.gibbs β) i q from
    LocDerivative.ambientDensity_eq X g b β i q]
  rfl

/-- The Bayes law has density equal to the exponential of minus the reverse action. -/
theorem reverseAction_withDensity {n : ℕ} (hn : 2 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k)
    (V : Config (X.Grp (i + 1)) n) :
    X.locBelow g b β i V =
      (productUnif (X.Grp i) n).withDensity
        (fun q => ENNReal.ofReal (Real.exp (-X.liftReverseAction g b β i q V))) := by
  unfold TorusChain.locBelow
  congr 1
  funext q
  have hq := (LocHistoryProof.density_regularity X g b β BlockKernel.proof A hn
    hr i (Nat.le_succ i)).2 q
  have hV := (LocHistoryProof.density_regularity X g b β BlockKernel.proof A hn
    hr (i + 1) le_rfl).2 V
  have ht := LocHistoryProof.transition_pos X g b BlockKernel.proof A hn i
    (hr i (by omega)).1 (hr i (by omega)).2 q V
  unfold TorusChain.liftReverseAction TorusChain.locAction
  rw [← Real.exp_log (div_pos (mul_pos hq ht) hV), Real.log_div (mul_pos hq ht).ne' hV.ne',
    Real.log_mul hq.ne' ht.ne']
  congr 2
  ring

open Classical in
private theorem exponential_density_ibp {G : Type*} [Fintype G] {n : ℕ}
    (x : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    (F c D : (G → Amb n) → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : ContDiff ℝ 1 c) (hD : ContDiff ℝ 1 D) (w : ℝ) :
    let μ := (productUnif G n).withDensity
      (fun q => ENNReal.ofReal (Real.exp (-D (ambientConfig q))))
    let L := fun q : Config G n => w * c (ambientConfig q) *
      rotDeriv x R F (ambientConfig q)
    let K := fun q : Config G n => w *
      (c (ambientConfig q) * rotDeriv x R D (ambientConfig q) -
        rotDeriv x R c (ambientConfig q)) * F (ambientConfig q)
    Integrable L μ ∧ Integrable K μ ∧
      (∫ q, L q ∂μ) = ∫ q, K q ∂μ := by
  intro μ L K
  have : IsFiniteMeasure (productUnif G n) := by
    unfold productUnif sphUnif
    infer_instance
  obtain ⟨hL, hK, he⟩ := RotationIBP.proof n x R F D c (fun _ => w)
    hR hF hD hc (integrable_const w) (fun _ _ _ => rfl)
  let d := fun q : Config G n => ENNReal.ofReal (Real.exp (-D (ambientConfig q)))
  have hd : Measurable d :=
    (hD.neg.exp.continuous.comp LocFreeMoment.continuous_ambientConfig).measurable.ennreal_ofReal
  have hfinite : ∀ᵐ q ∂productUnif G n, d q < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have eL : (fun q => (d q).toReal • L q) =
      (fun q => (w * Real.exp (-D (ambientConfig q)) * c (ambientConfig q)) •
        rotDeriv x R F (ambientConfig q)) := by
    funext q
    simp only [d, L, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    ring
  have eK : (fun q => (d q).toReal • K q) =
      (fun q => (w * Real.exp (-D (ambientConfig q)) *
        (c (ambientConfig q) * rotDeriv x R D (ambientConfig q) -
          rotDeriv x R c (ambientConfig q))) • F (ambientConfig q)) := by
    funext q
    simp only [d, K, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    ring
  change Integrable L ((productUnif G n).withDensity d) ∧
    Integrable K ((productUnif G n).withDensity d) ∧ _
  rw [integrable_withDensity_iff_integrable_smul' hd hfinite,
    integrable_withDensity_iff_integrable_smul' hd hfinite, eL, eK]
  refine ⟨hL, hK, ?_⟩
  change (∫ q, L q ∂(productUnif G n).withDensity d) =
    ∫ q, K q ∂(productUnif G n).withDensity d
  rw [integral_withDensity_eq_integral_toReal_smul hd hfinite,
    integral_withDensity_eq_integral_toReal_smul hd hfinite, eL, eK]
  exact he

/-- Reverse-law adjoint of a site rotation with a smooth coefficient and fixed future multiplier. -/
theorem reverse_integral_by_parts {n : ℕ} (hn : 2 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k)
    (V : Config (X.Grp (i + 1)) n) (x : X.Grp i) (R : Amb n →L[ℝ] Amb n)
    (hR : SpinSkew R) (F c : Config (X.Grp i) n → ℝ)
    (hF : ∃ f : (X.Grp i → Amb n) → ℝ, ContDiff ℝ 1 f ∧
      ∀ q, f (ambientConfig q) = F q)
    (hc : ∃ f : (X.Grp i → Amb n) → ℝ, ContDiff ℝ 1 f ∧
      ∀ q, f (ambientConfig q) = c q) (w : ℝ) :
    let μ := X.locBelow g b β i V
    let L := fun q => w * c q * locWordDeriv [(x, R)] F q
    let K := fun q => w *
      (c q * locWordDeriv [(x, R)] (fun p => X.liftReverseAction g b β i p V) q -
        locWordDeriv [(x, R)] c q) * F q
    Integrable L μ ∧ Integrable K μ ∧
      (∫ q, L q ∂μ) = ∫ q, K q ∂μ := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨a, ha, ea⟩ := hc
  obtain ⟨D, hD, eD⟩ := reverseAction_smooth hn X g A b β i hr V
  have hD' : ContDiff ℝ 1 D := hD.of_le (by simp)
  have hμ := reverseAction_withDensity hn X g A b β i hr V
  have ef' : F = fun q => f (ambientConfig q) := funext fun q => (ef q).symm
  have ea' : c = fun q => a (ambientConfig q) := funext fun q => (ea q).symm
  have eD' : (fun p => X.liftReverseAction g b β i p V) =
      fun q => D (ambientConfig q) := funext fun q => (eD q).symm
  rw [ef', ea', eD', hμ]
  simp only [← eD, locWordDeriv_singleton_eq_rotDeriv x R hR
    (hf.differentiable (by simp)), locWordDeriv_singleton_eq_rotDeriv x R hR
    (ha.differentiable (by simp)), locWordDeriv_singleton_eq_rotDeriv x R hR
    (hD'.differentiable (by simp))]
  exact exponential_density_ibp x R hR f a D hf ha hD' w

end SigmaModel.Tools
