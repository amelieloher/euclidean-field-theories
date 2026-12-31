module

public import SigmaModel.Proofs.Spin.SameAncestor.CompanionTests
public import SigmaModel.Proofs.Spin.Prediction.ScalarDefect

/-! L3673–L3676: transfer the two signed companion moments by applying the
scalar weak identity at the common centre. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory SpinPredictionBounds Classical
open scoped ENNReal NNReal

/-- The scalar expectation bound from the divergence transfer, with
constant site-derivative budget. -/
theorem local_scalar_transfer {L r n i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (S S' : Finset Lattice) (o : Lattice) (D : SpinAuxiliary L r n)
    (Cd M B : ℝ) (hCd : 0 ≤ Cd) (hB : 0 ≤ B)
    (hs : ScalarTransferAt X g b β (i := i) S S' o D 1 Cd M)
    (f : (S → Amb n) → ℝ) (hf : SpinCOne f)
    (hb : ∀ q : Config S n, |f (ambientConfig q)| ≤ B)
    (hd : ∀ (q : Config S n) y, spinSiteDeriv f q y ≤ ENNReal.ofReal B) :
    let F := fun q => f (ambientConfig (spinRestrict (X.per i) S q))
    let Q := fun V : Config (X.Grp (i+1)) n =>
      if spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V) then
        D.predict (g i) (fun q => f (fun y => q (SpinContraction.inputLabel (g i) o y.1)))
          (SpinAuxiliary.pullOutput (L := L) (r := r) (X.per (i+1)) ((g i).index o) V) else 0
    StronglyMeasurable Q ∧ SpinLpLe (X.locMarginal g b β (i+1)) 1
      (fun V => (∫ q, F q ∂X.locBelow g b β i V)-Q V) (2*Cd*B*(b i)^(-M)) := by
  classical
  intro F Q
  have hbpos : 0 < b i := (hr i (by omega)).2
  obtain ⟨hQ,err,herr,hw⟩ := hs f B (fun _ => B) hB hf hb (fun q y => ⟨hB,hd q y⟩)
  refine ⟨hQ,?_⟩
  have hsup : sSup (insert 0 (Set.range (fun _ : S => B))) ≤ B := by
    apply csSup_le (Set.insert_nonempty _ _)
    rintro y (hy | hy)
    · simpa [hy] using hB
    · obtain ⟨_,rfl⟩ := hy
      exact le_rfl
  have he : Cd*(b i)^(-M)*(B+sSup (insert 0 (Set.range (fun _ : S => B)))) ≤
      2*Cd*B*(b i)^(-M) := by
    have h : B+sSup (insert 0 (Set.range (fun _ : S => B))) ≤ B+B :=
      add_le_add_right hsup B
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg hCd (Real.rpow_nonneg hbpos.le _))).trans_eq ?_
    ring
  have hf' : StronglyMeasurable F :=
    ((continuous_config hf).comp (show Continuous (spinRestrict (X.per i) S (n := n)) from
      continuous_pi fun y => continuous_apply _)).stronglyMeasurable
  refine transfer_scalar_mean hn hcomp hr F Q hf' hQ B _ hB (by positivity) (fun q => hb _) err
    ⟨herr.1,herr.2.trans (ENNReal.ofReal_le_ofReal he)⟩ hw

/-- Transfer the vector companion and its squared norm. The auxiliary
moments are evaluated with the same good-output indicator. -/
theorem local_companion_transfer {L r n l i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (S S' : Finset Lattice) (o : Lattice) (D : SpinAuxiliary L r n)
    (Cd M B : ℝ) (hCd : 0 ≤ Cd) (hB : 0 ≤ B)
    (hnoise : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b*(2*D.σ^20) < 1)
    (hs : ScalarTransferAt X g b β (i := i) S S' o D 1 Cd M)
    (F : (S → Amb n) → Tensor n l) (hF : ContDiff ℝ 1 F)
    (hBound : ∀ q : Config S n, ‖F (ambientConfig q)‖ ≤ B ∧
      ‖fderiv ℝ F (ambientConfig q)‖ ≤ B) :
    let F₀ := fun q => F (ambientConfig (spinRestrict (X.per i) S q))
    let aux := fun V => SpinAuxiliary.pullOutput (L := L) (r := r)
      (X.per (i+1)) ((g i).index o) V
    let f := fun q : Config ((spinAux L r).Grp 0) n =>
      F (fun y => q (SpinContraction.inputLabel (g i) o y.1))
    let good := fun V => spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V)
    let Q := fun V : Config (X.Grp (i+1)) n => if good V then D.predict (g i) f (aux V) else 0
    let H := fun V : Config (X.Grp (i+1)) n =>
      if good V then D.predict (g i) (fun q => ‖f q‖^2) (aux V) else 0
    (∀ v, ‖Q v‖ ≤ B) → (∀ v, |H v| ≤ B^2) →
    StronglyMeasurable Q ∧ StronglyMeasurable H ∧
    |(∫ V, spinContractedCovariance (X.locBelow g b β i V) F₀ F₀
      ∂X.locMarginal g b β (i+1)) -
      (∫ V, H V-‖Q V‖^2 ∂X.locMarginal g b β (i+1))| ≤
        (4*Cd*B^2*(1+Fintype.card (Fin l → Fin n)))*(b i)^(-M) := by
  classical
  intro F₀ aux f good Q H hQB hHB
  let ν := X.locMarginal (n := n) g b β (i+1)
  let K := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β (i+1) X hcomp hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let : ProbabilityTheory.IsMarkovKernel K :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag (by omega) hr i (by omega)
  have hK (V : Config (X.Grp (i+1)) n) : K V = X.locBelow g b β i V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr i (by omega) V
  have hbpos : 0 < b i := (hr i (by omega)).2
  have hC : SpinCOne F := ⟨Set.univ,isOpen_univ,hF.contDiffOn,fun _ => Set.mem_univ _⟩
  have hT := companion_scalar_tests F hF B hB hBound
  have hE (j : Fin l → Fin n) := local_scalar_transfer hn hcomp hr S S' o D Cd M B
    hCd hB hs (fun q => F q j) (hT.1 j).1 (hT.1 j).2.1 (hT.1 j).2.2
  have hQe (j : Fin l → Fin n) (V : Config (X.Grp (i+1)) n) :
      (if good V then D.predict (g i) (fun q => f q j) (aux V) else 0) = Q V j := by
    by_cases hv : good V
    · simp only [Q,hv,ite_true]
      exact predict_coordinate D (g i) o F hC hnoise hσ hsmall j (aux V)
    · simp [Q,hv]
  have hQ : StronglyMeasurable Q := by
    have he : Q = fun V => WithLp.toLp 2 fun j => Q V j := by
      funext V
      exact (WithLp.toLp_ofLp 2 (Q V)).symm
    have hm : Measurable (fun V j => Q V j) := measurable_pi_iff.mpr fun j => by
      have H := (hE j).1.measurable
      change Measurable (fun V => if good V then D.predict (g i)
        (fun q => f q j) (aux V) else 0) at H
      simp_rw [hQe j] at H
      exact H
    rw [he]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin l → Fin n => ℝ)).measurable.comp
      hm |>.stronglyMeasurable
  have hf₀ : StronglyMeasurable F₀ :=
    ((continuous_config hC).comp (show Continuous (spinRestrict (X.per i) S (n := n)) from
      continuous_pi fun y => continuous_apply _)).stronglyMeasurable
  have hF₀B (q) : ‖F₀ q‖ ≤ B := (hBound _).1
  have hfi (V) : Integrable F₀ (K V) :=
    (integrable_const B).mono' hf₀.aestronglyMeasurable (ae_of_all _ hF₀B)
  have hcoord (j : Fin l → Fin n) :
      SpinLpLe ν 1 (fun V => ((∫ q, F₀ q ∂K V)-Q V) j) (2*Cd*B*(b i)^(-M)) := by
    let π := EuclideanSpace.proj (𝕜 := ℝ) j
    have he (V) : ((∫ q, F₀ q ∂K V)-Q V) j =
        (∫ q, F₀ q j ∂K V)-Q V j := by
      change π ((∫ q, F₀ q ∂K V)-Q V) = _
      rw [map_sub,← π.integral_comp_comm (hfi V)]
      rfl
    simp_rw [he,hK]
    have H := (hE j).2
    change SpinLpLe ν 1 (fun V => (∫ q, F₀ q j ∂X.locBelow g b β i V) -
      (if good V then D.predict (g i) (fun q => f q j) (aux V) else 0)) _ at H
    simp_rw [hQe j] at H
    exact H
  have h₁ := tensor_lp_coordinates ν 1 le_rfl
    (fun V => (∫ q, F₀ q ∂K V)-Q V) (hf₀.integral_kernel.sub hQ)
    (2*Cd*B*(b i)^(-M)) (by positivity) hcoord
  have h₂ := local_scalar_transfer hn hcomp hr S S' o D Cd M (2*B^2)
    hCd (by positivity) hs (fun q => ‖F q‖^2) hT.2.1
    (fun q => (hT.2.2.1 q).trans (by nlinarith [sq_nonneg B])) hT.2.2.2
  have hH : StronglyMeasurable H := h₂.1
  have h₂' : SpinLpLe ν 1 (fun V => (∫ q, ‖F₀ q‖^2 ∂K V)-H V)
      (2*Cd*(2*B^2)*(b i)^(-M)) := by
    simp_rw [hK]
    exact h₂.2
  have h := covariance_moment_transfer ν K F₀ hf₀ B _ _ hB (by positivity)
    (by positivity) hF₀B Q H hQ hH hQB hHB h₁ h₂'
  simp_rw [hK] at h
  refine ⟨hQ,hH,h.trans_eq ?_⟩
  ring

end SigmaModel.SpinSameAncestor
