module

public import SigmaModel.Proofs.Spin.SameAncestor.LocalTransfer
public import SigmaModel.Proofs.Spin.SameAncestor.GoodAverage
public import SigmaModel.Proofs.Spin.SameAncestor.RealizedChart

/-! L3673–L3697 and L3727: expected conditional variance of the signed
companion on the actual period. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory SpinContraction SpinPredictionBounds Classical
open scoped ENNReal NNReal

/-- Average the pointwise expansion after weak-divergence moment transfer. -/
theorem actual_companion_covariance {L n l i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (φ : ℝ → ℝ) (hg : g i = ordinaryGrid φ L) (o : Lattice)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (x : spinWindow o (spinRadius 1 (b i)))
    (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 (b (i+1))))
    (hS : ∀ y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 (b i))).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 (b (i+1))))
    (J B C K Cd M δ lead : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hCd : 0 ≤ Cd)
    (hnoise : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hclip : |spinNoise D.b| * (2*D.σ^20) ≤ 1/2)
    (F : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n l)
    (hF : ContDiff ℝ 1 F)
    (hBound : ∀ q : Config (spinWindow o (spinRadius 1 (b i))) n,
      ‖F (ambientConfig q)‖ ≤ B ∧ ‖fderiv ℝ F (ambientConfig q)‖ ≤ B)
    (hs : ScalarTransferAt X g b β (i := i) (spinWindow o (spinRadius 1 (b i)))
      (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 (b (i+1)))) o D 1 Cd M)
    (hLead : |lead| ≤ K*spinNoise (b i)^2)
    (hpoint : ∀ (V : Config (spinWindow ((ordinaryGrid φ L).index o)
          (spinRadius 1 (b (i+1)))) n), spinGood (b (i+1)) 3 V →
        let P := stepPoint (b i) (b (i+1)) J D φ o x Y hS V
        IsProbabilityMeasure P.law ∧
        (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (f : (spinWindow o (spinRadius 1 (b i)) → Amb n) → E),
          D.predict (ordinaryGrid φ L) (fun q => f (fun y => q (P.inLabel y))) P.output =
            ∫ z, f (ambientConfig (P.q z)) ∂P.law) ∧
        |spinContractedCovariance P.law (fun z => F (ambientConfig (P.q z)))
          (fun z => F (ambientConfig (P.q z))) - lead| ≤
          C*(spinNoise (b i)^4*δ^2*P.outputSize^6+spinNoise (b i)^5)) :
    let S := spinWindow o (spinRadius 1 (b i))
    let S' := spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 (b (i+1)))
    let ν := X.locMarginal (n := n) g b β (i+1)
    let size := fun V => (spinSize Y (b (i+1)) J (spinRestrict (X.per (i+1)) S' V)).toReal
    let good := {V : Config (X.Grp (i+1)) n |
      spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V)}
    Integrable (fun V => size V^6) ν → (∫ V, size V^6 ∂ν) ≤ K →
    ν goodᶜ ≤ ENNReal.ofReal (spinNoise (b i)^3) →
    let F₀ := fun q => F (ambientConfig (spinRestrict (X.per i) S q))
    |(∫ V, spinContractedCovariance (X.locBelow g b β i V) F₀ F₀ ∂ν)-lead| ≤
      4*Cd*B^2*(1+Fintype.card (Fin l → Fin n))*(b i)^(-M) +
        C*K*spinNoise (b i)^4*δ^2+(C+K)*spinNoise (b i)^5 := by
  classical
  intro S S' ν size good hsix hSix hBad F₀
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β (i+1) X hcomp hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let aux := fun V : Config (X.Grp (i+1)) n =>
    SpinAuxiliary.pullOutput (L := L) (r := spinRadius 1 (b i))
      (X.per (i+1)) ((g i).index o) V
  let f := fun q : Config ((spinAux L (spinRadius 1 (b i))).Grp 0) n =>
    F (fun y => q (inputLabel (g i) o y.1))
  let Q := fun V : Config (X.Grp (i+1)) n =>
    if V ∈ good then D.predict (g i) f (aux V) else 0
  let H := fun V : Config (X.Grp (i+1)) n =>
    if V ∈ good then D.predict (g i) (fun q => ‖f q‖^2) (aux V) else 0
  let P := fun V : Config (X.Grp (i+1)) n =>
    stepPoint (b i) (b (i+1)) J D φ o x Y hS (spinRestrict (X.per (i+1)) S' V)
  let R := fun V z => F (ambientConfig ((P V).q z))
  have hP (V) (hV : V ∈ good) := hpoint (spinRestrict (X.per (i+1)) S' V) hV
  have hAux (V) : aux V = (P V).output := by
    funext y
    change V ((X.per (i+1)).proj ((g i).index o + _)) =
      V ((X.per (i+1)).proj ((ordinaryGrid φ L).index o + _))
    rw [hg]
  have hRead (V) : (fun q => F (fun y => q ((P V).inLabel y))) = f := by
    funext q
    dsimp [P,f,stepPoint,PredictionPoint.inLabel]
    rw [hg]
  have hQval (V) (hV : V ∈ good) : Q V = ∫ z, R V z ∂(P V).law := by
    have h := (hP V hV).2.1 F
    dsimp only [Q]
    rw [ite_eq_left hV,hAux V,hg,← hRead V]
    exact h
  have hHval (V) (hV : V ∈ good) : H V = ∫ z, ‖R V z‖^2 ∂(P V).law := by
    have h := (hP V hV).2.1 (fun q => ‖F q‖^2)
    dsimp only [H]
    rw [ite_eq_left hV,hAux V,hg,← hRead V]
    exact h
  have hQB (V) : ‖Q V‖ ≤ B := by
    by_cases hV : V ∈ good
    · let : IsProbabilityMeasure (P V).law := (hP V hV).1
      rw [hQval V hV]
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => (hBound _).1)).trans_eq
        (by simp)
    · simpa [Q,hV] using hB
  have hHB (V) : |H V| ≤ B^2 := by
    by_cases hV : V ∈ good
    · let : IsProbabilityMeasure (P V).law := (hP V hV).1
      rw [hHval V hV,← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := B^2) ?_).trans_eq (by simp)
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBound _).1 2
    · simp [H,hV,sq_nonneg]
  have hsmall : spinNoise D.b*(2*D.σ^20) < 1 := by
    rw [abs_of_nonneg hnoise] at hclip
    linarith
  have ht := local_companion_transfer hn hcomp hr S S' o D Cd M B hCd hB
    hnoise hσ hsmall hs F hF hBound hQB hHB
  let E := fun V => H V-‖Q V‖^2
  have hE (V) (hV : V ∈ good) : |E V-lead| ≤
      C*(spinNoise (b i)^4*δ^2*size V^6+spinNoise (b i)^5) := by
    let : IsProbabilityMeasure (P V).law := (hP V hV).1
    have hq : Continuous (fun z => ambientConfig ((P V).q z)) :=
      continuous_pi fun y => point_readout_continuous (P V) hσ hclip y
    have hMem : MemLp (R V) 2 (P V).law :=
      MemLp.of_bound (hF.continuous.comp hq).aestronglyMeasurable B
        (ae_of_all _ fun _ => (hBound _).1)
    rw [show E V = spinContractedCovariance (P V).law (R V) (R V) by
      rw [variance_as_moments _ _ hMem]
      simp only [E,hQval V hV,hHval V hV]]
    exact (hP V hV).2.2
  have hZero (V) (hV : V ∉ good) : E V = 0 := by simp [E,Q,H,hV]
  have hEi : Integrable E ν := by
    refine (integrable_const (2*B^2)).mono'
      (ht.2.1.sub (ht.1.norm.pow 2)).aestronglyMeasurable ?_
    exact ae_of_all _ fun V => (norm_sub_le _ _).trans (by
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖Q V‖))]
      nlinarith only [hHB V,pow_le_pow_left₀ (norm_nonneg _) (hQB V) 2])
  have hG : MeasurableSet good :=
    (spinGood_measurable (b (i+1)) 3).preimage
      (lift_measurePreserving (X.per (i+1)) S' ν).measurable
  have hA := good_variance_average ν good hG E size hEi hsix C K (spinNoise (b i)) δ lead
    hC hK (inv_nonneg.mpr (Real.sqrt_nonneg _)) hSix hBad hLead hE hZero
  rw [show (∫ V, spinContractedCovariance (X.locBelow g b β i V) F₀ F₀ ∂ν)-lead =
    ((∫ V, spinContractedCovariance (X.locBelow g b β i V) F₀ F₀ ∂ν) -
      (∫ V, E V ∂ν)) + ((∫ V, E V ∂ν)-lead) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ht.2.2 hA).trans_eq (by ring))

end SigmaModel.SpinSameAncestor
