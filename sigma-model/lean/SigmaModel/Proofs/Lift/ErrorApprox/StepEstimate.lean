module

public import SigmaModel.Proofs.Lift.ErrorApprox.Smooth
public import SigmaModel.Proofs.Lift.ErrorApprox.OutputChoice
public import SigmaModel.Proofs.Lift.ErrorApprox.Moment
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Lift.Growth.WordBounds

/-! The one-column moment estimate combining the local divergence and score, L4064–L4068. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix
namespace SigmaModel.LiftErrorApproxProof

open Bg Tools

private theorem transition_extension {n : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ) (Ag : ℕ → ℝ)
    (hreg : (g i).IsRegular Ag) (hb : 0 < b i) :
    ∃ F : ((X.Grp i → Amb n) × (X.Grp (i+1) → Amb n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) F ∧ ∀ (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n),
        F (ambientConfig q,ambientConfig V) = Real.log (X.locTransition g b i q V) := by
  let T := LocDerivative.ambientTransition (n := n) X (g i) (b i) i
  have hs := LocDerivative.ambientTransition_smooth X BlockKernel.proof
    (by omega : 2 ≤ n) hreg hb i
  have hpos (p) : 0 < T p := Finset.prod_pos fun _ _ =>
    LocDerivative.blockKernel_pos (by omega : 0 < n) hreg _ _ _
  exact ⟨fun p => Real.log (T (p.2,p.1)),
    (hs.comp (contDiff_snd.prodMk contDiff_fst)).log fun p => (hpos _).ne',
    fun q V => rfl⟩

open Classical in
theorem estimate {n J : ℕ} (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ) (hc : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val+1)) n) (hU : LiftSmoothKernel U)
    (α : LiftLabel (X.Grp (i.val+1)) n) (S : Finset (LiftLabel (X.Grp i) n))
    (Ahat : Config (X.Grp i) n → ℝ)
    (hAhat : ∃ F : (X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) F ∧
      ∀ q, F (ambientConfig q) = Ahat q)
    (G : Config (X.Grp i) n → Config (X.Grp (i.val+1)) n → Prop)
    (hopen : ∀ V, IsOpen {q | G q V})
    (hG : MeasurableSet {p : Config (X.Grp i) n × Config (X.Grp (i.val+1)) n | G p.1 p.2})
    (p : ℝ≥0) (hp : 1 ≤ p) (K E A₀ B₀ BZ BN Q : ℝ)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀)
    (hBZ : 0 ≤ BZ) (hBN : 0 ≤ BN) (hQ : 0 ≤ Q)
    (hsupport : ∀ x ∉ S, ∀ q V, U q V x α = 0)
    (hcoef : ∀ x q V, |U q V x α| ≤ K)
    (hscore : ∀ x : LiftLabel (X.Grp i) n,
      StronglyMeasurable (liftBasisDeriv x (fun q => X.locAction g b β i q - Ahat q)) ∧
      eLpNorm (liftBasisDeriv x (fun q => X.locAction g b β i q - Ahat q)) p
        (X.locMarginal g b β i) ≤ ENNReal.ofReal E)
    (hnext : ∀ V, |liftBasisDeriv α (X.locAction g b β (i.val+1)) V| ≤ BN)
    (hZ : ∀ q V, |X.liftError g b β i U (Pi.single α 1) q V| ≤ BZ)
    (letBase :
      let f := fun q V => liftJointDiv
        (fun q V => Ahat q - Real.log (X.locTransition g b i q V)) U (Pi.single α 1) q V
      (∀ q V, G q V → |f q V| ≤ B₀) ∧
      ∀ q q' V, G q V → G q' V → |f q V - f q' V| ≤ A₀)
    (hprob : X.locHistoryLaw (n := n) g b β J {q | ¬G (q i.castSucc) (q i.succ)} ≤
      ENNReal.ofReal Q) :
    ∃ out : Config (X.Grp (i.val+1)) n → ℝ,
      MemLp out p (X.locMarginal g b β (i.val+1)) ∧
      let r := fun q : X.LocHistory J n =>
        X.liftError g b β i U (Pi.single α 1) (q i.castSucc) (q i.succ) - out (q i.succ)
      MemLp r p (X.locHistoryLaw g b β J) ∧
      eLpNorm r p (X.locHistoryLaw g b β J) ≤
        ENNReal.ofReal ((S.card:ℝ)*K*E+A₀+(BZ+B₀+BN)*Q^(1/(p:ℝ))) := by
  obtain ⟨F₀,hF₀,eF₀⟩ := marginal_action_extension hn X g b β Ag i
    (fun k hk => hr k (hk.trans i.isLt))
  obtain ⟨F₁,hF₁,eF₁⟩ := marginal_action_extension hn X g b β Ag (i.val+1)
    (fun k hk => hr k (by omega : k < J))
  obtain ⟨F,hF,eF⟩ := hAhat
  obtain ⟨T,hT,eT⟩ := transition_extension hn X g b i Ag (hr i i.isLt).1 (hr i i.isLt).2
  let W q V := Ahat q - Real.log (X.locTransition g b i q V)
  let U₀ q V := X.liftReverseAction (n := n) g b β i q V
  let U₁ q V := W q V - X.locAction g b β (i.val+1) V
  let f q V := liftJointDiv W U (Pi.single α 1) q V
  let z q V := X.liftError g b β i U (Pi.single α 1) q V
  let d := fun V => liftBasisDeriv α (X.locAction g b β (i.val+1)) V
  let score x := liftBasisDeriv x (fun q => X.locAction g b β i q - Ahat q)
  let μ := X.locHistoryLaw (n := n) g b β J
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).1
  have hW : ∃ H : ((X.Grp i → Amb n) × (X.Grp (i.val+1) → Amb n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) H ∧ ∀ q V, H (ambientConfig q,ambientConfig V) = W q V :=
    ⟨fun p => F p.1-T p, (hF.comp contDiff_fst).sub hT, fun q V => by simp [W,eF,eT]⟩
  have hU₀ : ∃ H : ((X.Grp i → Amb n) × (X.Grp (i.val+1) → Amb n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) H ∧ ∀ q V, H (ambientConfig q,ambientConfig V) = U₀ q V :=
    ⟨fun p => F₀ p.1-T p-F₁ p.2,
      ((hF₀.comp contDiff_fst).sub hT).sub (hF₁.comp contDiff_snd),
      fun q V => by simp [U₀,TorusChain.liftReverseAction,eF₀,eT,eF₁]⟩
  have hfm : Measurable (fun p : Config (X.Grp i) n × Config (X.Grp (i.val+1)) n =>
      f p.1 p.2) := jointDiv_measurable hU hW α
  have hzm : Measurable (fun p : Config (X.Grp i) n × Config (X.Grp (i.val+1)) n =>
      z p.1 p.2) := jointDiv_measurable hU hU₀ α
  have hd : Measurable d := by
    have h := (basisDeriv_smooth_right α (X := X.Grp i)
      (F := fun (_ : Config (X.Grp i) n) V => X.locAction g b β (i.val+1) V)
      ⟨fun p => F₁ p.2,hF₁.comp contDiff_snd,fun _ V => eF₁ V⟩)
    obtain ⟨R,hR,eR⟩ := h
    have hnon : Nonempty (Config (X.Grp i) n) := by
      let v : Amb n := EuclideanSpace.single ⟨0,by omega⟩ 1
      exact ⟨fun _ => ⟨v,mem_sphere_zero_iff_norm.mpr (by simp [v])⟩⟩
    let q := Classical.choice hnon
    rw [show d = fun V => R (ambientConfig q,ambientConfig V) by ext V; exact (eR q V).symm]
    exact hR.continuous.measurable.comp (measurable_const.prodMk
      LocDerivative.ambientConfig_continuous.measurable)
  have hnon : Nonempty (Config (X.Grp i) n) := by
    let v : Amb n := EuclideanSpace.single ⟨0,by omega⟩ 1
    exact ⟨fun _ => ⟨v,mem_sphere_zero_iff_norm.mpr (by simp [v])⟩⟩
  let _ := hnon
  obtain ⟨out,hmout,hout,heout⟩ := measurable_output_approximation hB₀ hopen
    (fun q => (measurable_const.prodMk measurable_id) hG)
    (fun q => hfm.comp (measurable_const.prodMk measurable_id)) letBase.1 letBase.2
  let o := out-d
  have hmo : Measurable o := hmout.sub hd
  have ho (V) : |o V| ≤ B₀+BN :=
    (abs_sub _ _).trans (add_le_add (hout V) (hnext V))
  have hsplit (q V) :
      z q V = f q V - d V + ∑ x ∈ S, U q V x α * score x q := by
    have h₀ := jointDiv_input_difference U α U₀ U₁
      (fun q => X.locAction g b β i q - Ahat q)
      (fun q V => by dsimp [U₀,U₁,W,TorusChain.liftReverseAction]; ring) q V
      ⟨fun p => F₀ p - T (p,ambientConfig V) - F₁ (ambientConfig V),
        ((hF₀.sub (hT.comp (contDiff_id.prodMk contDiff_const))).sub
          contDiff_const).differentiable (by simp),fun q => by
            simp [U₀,TorusChain.liftReverseAction,eF₀,eT,eF₁]⟩
      ⟨fun p => F p - T (p,ambientConfig V) - F₁ (ambientConfig V),
        ((hF.sub (hT.comp (contDiff_id.prodMk contDiff_const))).sub
          contDiff_const).differentiable (by simp),fun q => by simp [U₁,W,eF,eT,eF₁]⟩
    have h₁ := jointDiv_sub_output U α W (X.locAction g b β (i.val+1)) q V
      ⟨fun p => F (ambientConfig q) - T (ambientConfig q,p),
        (contDiff_const.sub (hT.comp (contDiff_const.prodMk contDiff_id))).differentiable
          (by simp),fun V => by simp [W,eF,eT]⟩
      ⟨F₁,hF₁.differentiable (by simp),eF₁⟩
    change z q V - liftJointDiv U₁ U (Pi.single α 1) q V = _ at h₀
    change liftJointDiv U₁ U (Pi.single α 1) q V = f q V - d V at h₁
    rw [h₁] at h₀
    have hsum : ∑ x, U q V x α * score x q = ∑ x ∈ S, U q V x α * score x q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [hsupport x hx,zero_mul]
    change z q V - (f q V - d V) = ∑ x, U q V x α * score x q at h₀
    rw [hsum] at h₀
    linarith
  let pr (q : X.LocHistory J n) := (q i.castSucc,q i.succ)
  have hpr : Measurable pr := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  let r (q : X.LocHistory J n) := z (q i.castSucc) (q i.succ)-o (q i.succ)
  have hmr : Measurable r := (hzm.comp hpr).sub (hmo.comp (measurable_pi_apply _))
  let v (q : X.LocHistory J n) := ∑ x ∈ S, U (q i.castSucc) (q i.succ) x α *
    score x (q i.castSucc)
  have hmf (x) : Measurable (fun q : X.LocHistory J n => score x (q i.castSucc)) :=
    (hscore x).1.measurable.comp (measurable_pi_apply _)
  have hmu (x) : Measurable (fun q : X.LocHistory J n => U (q i.castSucc) (q i.succ) x α) :=
    (smoothKernel_coeff_measurable hU x α).comp hpr
  have hmv : Measurable v := Finset.measurable_sum _ fun x _ => (hmu x).mul (hmf x)
  have hv : eLpNorm v p μ ≤ ENNReal.ofReal ((S.card:ℝ)*K*E) := by
    apply eLpNorm_weighted_sum (by exact_mod_cast hp) S _ _ hK
    · exact fun x _ => hmu x
    · exact fun x _ => hmf x
    · exact fun x _ q => hcoef x _ _
    · intro x _
      rw [history_level_eLpNorm hn hc hr i.castSucc p _ (hscore x).1.aestronglyMeasurable]
      exact (hscore x).2
  let good : Set (X.LocHistory J n) := {q | G (q i.castSucc) (q i.succ)}
  have hgood : MeasurableSet good := hpr hG
  have hbad (q : X.LocHistory J n) : |r q| ≤ BZ+B₀+BN :=
    (abs_sub _ _).trans (by linarith [hZ (q i.castSucc) (q i.succ),ho (q i.succ)])
  have hoMem : MemLp o p (X.locMarginal g b β (i.val+1)) := by
    let : IsProbabilityMeasure (X.locMarginal (n := n) g b β (i.val+1)) :=
      (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).2 i.succ |>.2.2.1
    exact MemLp.of_bound hmo.aestronglyMeasurable (B₀+BN) (.of_forall fun V => ho V)
  refine ⟨o,hoMem,MemLp.of_bound hmr.aestronglyMeasurable _ (.of_forall hbad),?_⟩
  apply error_moment hp hmr hmv hgood hA₀ (by positivity) hQ (by positivity) _ _ hprob hv
  · intro q hq
    have h := hsplit (q i.castSucc) (q i.succ)
    change z _ _ = f _ _ - d _ + v q at h
    have he : r q - v q = f (q i.castSucc) (q i.succ) - out (q i.succ) := by
      dsimp [r,o]; linarith
    rw [he]
    exact heout _ _ hq
  · exact fun q _ => hbad q

end SigmaModel.LiftErrorApproxProof
