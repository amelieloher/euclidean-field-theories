module

public import SigmaModel.Proofs.Spin.Divergence.SliceAssembly
public import SigmaModel.Proofs.Spin.Divergence.ErrorLp

/-!
# Divergence transfer at a fixed level
L3308–L3317, L3358–L3371. The fixed-output charts provide one measurable
error with a weak divergence identity at every output. Integrate the
pointwise comparison under the true two-level marginal.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace Matrix ENNReal NNReal

namespace SigmaModel.SpinDivergence

open Bg
noncomputable section

theorem test_pull_measurable {S G : Type} [Fintype S] {n : ℕ}
    (f : (S → Amb n) → ℝ) (hf : SpinCOne f) (ι : S → G) :
    Measurable (fun q : Config G n => f (fun y => q (ι y))) := by
  obtain ⟨F,hF,he⟩ := spinCOne_extension f hf
  have hq : (fun q : Config G n => f (fun y => q (ι y))) =
      fun q => F (fun y => q (ι y)) := funext fun q =>
    (Filter.EventuallyEq.eq_of_nhds (he (fun y => q (ι y)))).symm
  rw [hq]
  exact hF.continuous.measurable.comp
    (measurable_pi_iff.mpr fun y => measurable_subtype_coe.comp (measurable_pi_apply (ι y)))

open Classical in
theorem fixed_level_transfer {L r n i : ℕ} [NeZero L]
    (C : TransferConstants n) (X : TorusChain) (K : StepRules) (b : ℕ → ℝ) (β : ℝ)
    (Ag : ℕ → ℝ) (hn : 3 ≤ n) (hc : X.IsCompatible K.grid (i+1))
    (hreg : ∀ k < i+1, (K.grid k).IsRegular Ag ∧ 0 < b k)
    (D : SpinAuxiliary L r n) (hb : D.b = b i) (hσ : 2 ≤ D.σ)
    (hsmall : spinNoise D.b*(2*D.σ^20) < 1)
    (o : Lattice) (Z : TransferGeometry (L := L) (r := r) (K.grid i) (X.per i) (X.per (i+1)) o)
    (S' : Finset Lattice)
    (hbudget : ∀ V : Config (X.Grp (i+1)) n,
      spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) →
      ∃ W : WeightedAuxiliary (G := X.Grp i) D (K.grid i)
        (SpinAuxiliary.pullOutput (X.per (i+1)) ((K.grid i).index o) V)
        C.α C.P₀ (1/2) (spinNoise D.b), W.chart.label = Z.label)
    (R : ℕ) (hT : (X.per i).Long (4*(R : ℝ)+1))
    (hX : ((spinAux L r).per 0).Long (4*(R : ℝ)+1))
    (F : (spinWindow 0 R → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (P : ℝ) (hP : 0 ≤ P)
    (hpatch : ∀ q : Config (spinWindow 0 R) n, ∀ x U, SpinSkew U → ‖U‖ ≤ 1 →
      |rotDeriv x U F (ambientConfig q)| ≤ P)
    (hD : ∀ q, foldedPatchAction ((spinAux L r).per 0) R hX F (ambientConfig q) = D.action q)
    (F₀ : Lattice → Config Lattice n → ℝ)
    (hF₀ : ∀ q, foldedPatchAction (X.per i) R hT F (ambientConfig q) =
      spinActionFold (X.per i) F₀ q)
    (p : ℝ≥0) (hp : 1 ≤ p) (δ ε C' : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hscore : SpinScoreLe K X β b i F₀ p ε)
    (hcard : (Fintype.card ((spinAux L r).Grp 0 × RotPlane n):ℝ)*ε ≤ δ)
    (J : ℕ) (hsc : SliceScales C D R P δ J o)
    (hC' : 3 ≤ C') (hCsp : C.Cspatial*(max 1 (14/C.α))^10 ≤ C')
    (bad : Set (Config (X.Grp i) n × Config (X.Grp (i+1)) n)) (hbad : MeasurableSet bad)
    (htail : (X.spinJoint K.grid b β i bad)^((p:ℝ)⁻¹) ≤ ENNReal.ofReal δ)
    (hgood : ∀ q : Config (X.Grp i) n, ∀ V : Config (X.Grp (i+1)) n, (q,V) ∉ bad →
      spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) ∧
      spinGood D.b 3 (spinRestrict (X.per i) (spinWindow o (6*r)) q) ∧
      ‖(q ((X.per i).proj o) : Amb n) - (SpinAuxiliary.pole
        (SpinAuxiliary.pullOutput (L := L) (r := r) (X.per (i+1)) ((K.grid i).index o) V) : Amb n)‖
      ≤ spinNoise D.b*Real.log D.b/3)
    (f : (spinWindow o r → Amb n) → ℝ) (Mf : ℝ) (hMf : 0 ≤ Mf)
    (hf : SpinCOne f) (hM : ∀ q : Config (spinWindow o r) n, |f (ambientConfig q)| ≤ Mf)
    (m : spinWindow o r → ℝ) (hm : ∀ y, 0 ≤ m y)
    (hsite : ∀ q : Config (spinWindow o r) n, ∀ y,
      spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) :
    let g := K.grid i
    let f₀ := fun q => f (ambientConfig (spinRestrict (X.per i) (spinWindow o r) q))
    let f₁ := fun q : Config ((spinAux L r).Grp 0) n => f (fun y => q (Z.sourceIndex y))
    let Q := fun V : Config (X.Grp (i+1)) n =>
      if spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) then
        D.predict g f₁ (SpinAuxiliary.pullOutput (X.per (i+1)) (g.index o) V) else 0
    let u := fun q : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      spinTransferredField D g (X.per i) (X.per (i+1)) o S' (b (i+1)) f₁ J q.1 q.2
    StronglyMeasurable Q ∧ ∃ err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ,
      StronglyMeasurable u ∧
      SpinLpLe (X.spinJoint K.grid b β i) p err
        (C'*δ*(Mf+sSup (insert 0 (Set.range m)))) ∧
      (∀ V, SpinWeakDivergence (X.locBelow K.grid b β i V)
        (fun q => u (q,V)) (fun q => f₀ q - Q V - err (q,V))) ∧
      ∀ q V x, (x ∉ (spinWindow o (6*r)).image (X.per i).proj → u (q,V) x = 0) ∧
        ‖u (q,V) x‖ ≤ C'*spinNoise D.b^2*
          ∑ y : spinWindow o r, Real.exp (-(C.α/14)*(X.per i).dist x ((X.per i).proj y.1)/D.σ^6)*
            spinDecay ((X.per i).dist x ((X.per i).proj y.1))*m y := by
  classical
  intro g f₀ f₁ Q u
  let T := X.per i
  let T' := X.per (i+1)
  let Ω := Config (X.Grp i) n × Config (X.Grp (i+1)) n
  let Y := spinAux L r
  let M := sSup (insert 0 (Set.range m))
  have hM₀ : 0 ≤ M := source_sup_nonneg m
  have hb₀ : 0 < D.b := hb ▸ (hreg i (by omega)).2
  have hγ := SpinPredictionBounds.noise_pos hb₀
  have hσ₀ : 0 < D.σ := by linarith
  have hg := (hreg i (by omega)).1
  have haux := folded_patch_smooth (Y.per 0) R hX F hF
  have hact : Continuous D.action := by
    rw [show D.action = fun q => foldedPatchAction (Y.per 0) R hX F (ambientConfig q) from
      funext fun q => (hD q).symm]
    exact haux.continuous.comp LocDerivative.ambientConfig_continuous
  have hW := auxiliary_potential_continuous D g hγ.le hσ₀ hsmall hact
    (auxiliary_cost_continuous g Ag D.b (by omega) hg hb₀)
  have hf₀ : Measurable f₀ := test_pull_measurable f hf (fun y => T.proj y.1)
  have hf₁ : Measurable f₁ := test_pull_measurable f hf Z.sourceIndex
  have hpred := auxiliary_predict_measurable D g hγ.le hσ₀ hsmall hW f₁ hf₁
  let v := fun V : Config (X.Grp (i+1)) n => SpinAuxiliary.pullOutput (L := L) (r := r)
    T' (g.index o) V
  have hv : Measurable v := measurable_pi_iff.mpr fun y => measurable_pi_apply _
  have hQ : Measurable Q := Measurable.ite
    ((SpinPredictionBounds.spinGood_measurable (b (i+1)) 3).preimage
      (measurable_pi_iff.mpr fun y => measurable_pi_apply (T'.proj y.1)))
    (hpred.comp hv) measurable_const
  have hu : StronglyMeasurable u := transferred_field_measurable D g T T' o S' (b (i+1))
    J f₁ hf₁ hγ.le hσ₀ hsmall hW
  obtain ⟨U,hU,hUeq⟩ := marginal_action_extension X K.grid b β Ag (by omega : 2 ≤ n)
    i (fun k hk => hreg k (by omega))
  let A := fun V w => U w + observationAction g D.b T T' hg.lawful Z.actual_coarse V w -
    X.locAction K.grid b β (i+1) V
  let e := fun q : Config (X.Grp i) n => fun x : Y.Grp 0 => fun a : RotPlane n =>
    rotDeriv (Z.label x) (planeGenerator a) U (ambientConfig q) -
      rotDeriv (Z.label x) (planeGenerator a) (foldedPatchAction T R hT F) (ambientConfig q)
  let sp := fun x : X.Grp i => C.Cspatial*(max 1 (14/C.α))^10*spinNoise D.b^2*
    ∑ y : spinWindow o r, Real.exp (-(C.α/14)*T.dist x (T.proj y.1)/D.σ^6)*
      spinDecay (T.dist x (T.proj y.1))*m y
  have hsp (x) : 0 ≤ sp x := by
    apply mul_nonneg (by positivity [C.Cspatial_nonneg])
    exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (by have hd := Tools.dist_nonneg T x (T.proj y.1); unfold spinDecay; positivity)) (hm y)
  have hslices (V : Config (X.Grp (i+1)) n) :
      ∃ W : (X.Grp i → Amb n) → X.Grp i → Amb n, ContDiff ℝ 1 W ∧
        (∀ q, W (ambientConfig q) = u (q,V)) ∧
        (∀ q x, ‖u (q,V) x‖ ≤ sp x) ∧
        ∀ q, |f₀ q-Q V-sphereDivergence (A V) W q| ≤
          (if (q,V) ∈ bad then 2*Mf+M else 0)+δ*(Mf+M)+M*∑ x,∑ a, |e q x a| := by
    by_cases hV : spinGood (b (i+1)) 3 (spinRestrict T' S' V)
    · obtain ⟨W,hWlabel⟩ := hbudget V hV
      obtain ⟨W',hWs,hWeq,hWsp,hWerr⟩ :=
        slice_assembly C T T' o Z S' (b (i+1)) V hV W hWlabel Ag (by omega) hg hb₀
          R hT hX F hF P δ hP hδ hpatch hD J hsc U (hU.differentiable (by simp))
          (X.locAction K.grid b β (i+1) V) (fun q => (q,V) ∉ bad)
          (fun q hq => (hgood q V hq).2) f Mf hMf hf hM m hm hsite
      refine ⟨W',hWs,hWeq,hWsp,fun q => ?_⟩
      rw [show Q V = D.predict g f₁ (v V) by dsimp only [Q]; rw [ite_eq_left hV]]
      by_cases hh : (q,V) ∈ bad
      · simpa only [hh,not_true_eq_false,ite_false,ite_true] using hWerr q
      · simpa only [hh,not_false_eq_true,ite_true,ite_false] using hWerr q
    · have hzero (q : Config (X.Grp i) n) : u (q,V) = 0 := by
        funext x
        dsimp only [u,spinTransferredField]
        change ¬ spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) at hV
        simp only [hV,false_and,ite_false,Pi.zero_apply]
      refine ⟨fun _ => 0,contDiff_const,fun q => (hzero q).symm,
        fun q x => by rw [hzero,Pi.zero_apply,norm_zero]; exact hsp x,fun q => ?_⟩
      have hbadq : (q,V) ∈ bad := by
        by_contra hh
        exact hV (hgood q V hh).1
      rw [sphereDivergence_zero,show Q V = 0 by dsimp only [Q]; rw [ite_eq_right hV],
        sub_zero,sub_zero,ite_eq_left hbadq]
      have hfq : |f₀ q| ≤ Mf := hM (spinRestrict T (spinWindow o r) q)
      exact hfq.trans (by
        have hsum : 0 ≤ ∑ x, ∑ a, |e q x a| := Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith [mul_nonneg hδ (add_nonneg hMf hM₀),mul_nonneg hM₀ hsum])
  choose W hWs hWeq hWsp hWerr using hslices
  have hA (V) := reverse_action_extension X K.grid b β Ag (by omega : 2 ≤ n) i hreg
    Z.actual_coarse U hU hUeq V
  have hA₁ (V : Config (X.Grp (i+1)) n) : ContDiff ℝ 1 (A V) := by
    have H := (hA V).1.of_le (m := 1) (by simp)
    simpa only [A,hb] using H
  have hAeq (V q) : A V (ambientConfig q) = X.liftReverseAction K.grid b β i q V := by
    simpa only [A,hb] using (hA V).2 q
  let err := fun q : Ω => f₀ q.1-Q q.2-sphereDivergence (A q.2) (W q.2) q.1
  obtain ⟨herr,hweak⟩ := joint_residual_weak X K.grid b β Ag (by omega : 2 ≤ n) i hreg
    A W hA₁ hAeq hWs u hu.measurable hWeq (fun q V x =>
      transferred_field_tangent D g T T' o S' (b (i+1)) J f₁ hγ hσ hsmall q V x)
    f₀ Q hf₀ hQ
  refine ⟨hQ.stronglyMeasurable,err,hu,?_,hweak,fun q V x => ⟨?_,?_⟩⟩
  · let μ := X.spinJoint (n := n) K.grid b β i
    let ν := X.locHistoryLaw (n := n) K.grid b β (i+1)
    let : IsProbabilityMeasure ν :=
      (LocHistoryMarginals.proof n hn K.grid Ag b β (i+1) X hc hreg).1
    let read : X.LocHistory (i+1) n → Ω := fun q => (q ⟨i,by omega⟩,q ⟨i+1,by omega⟩)
    have hread : Measurable read := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    let : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).2 inferInstance
    have he (j : Y.Grp 0 × RotPlane n) : SpinLpLe μ p (fun q : Ω => e q.1 j.1 j.2) ε :=
      score_error_joint X K b β Ag hn hc hreg F₀ p ε hscore U (foldedPatchAction T R hT F)
        (hU.differentiable (by simp)) ((folded_patch_smooth T R hT F hF).differentiable (by simp))
        hUeq hF₀ (Z.label j.1) j.2
    have h := residual_lp μ p hp err herr bad hbad (2*Mf+M) (δ*(Mf+M)) M
      (by positivity) (by positivity) hM₀ δ hδ htail (fun j : Y.Grp 0 × RotPlane n =>
        fun q : Ω => e q.1 j.1 j.2) ε hε he (fun q => by
          have hh := hWerr q.2 q.1
          rwa [Set.indicator_apply, Fintype.sum_prod_type] )
    refine ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    calc
      _ ≤ (2*Mf+M)*δ + δ*(Mf+M) + M*δ := by
        rw [mul_assoc M]; gcongr
      _ = 3*δ*(Mf+M) := by ring
      _ ≤ _ := by gcongr
  · exact transferred_field_support D g T T' o S' (b (i+1)) J f₁ Z.window q V x
  · refine (hWsp V q x).trans ?_
    dsimp only [sp]
    gcongr
    exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (by have hd := Tools.dist_nonneg T x (T.proj y.1); unfold spinDecay; positivity)) (hm y)

end

end SigmaModel.SpinDivergence

