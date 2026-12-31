module

public import SigmaModel.Proofs.Spin.Covariance.NearTransfer
public import SigmaModel.Proofs.Spin.Covariance.RealizedNear
public import SigmaModel.Proofs.Spin.Covariance.NearPair

/-! L3673–L3698. Identify the three auxiliary scalar moments with the
contracted covariance in the realized fixed-pole chart. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinContraction SpinPredictionBounds

@[expose] noncomputable def nearPrediction {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (o : Lattice)
    (F G : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (V : Config (X.Grp (i+1)) n) : ℝ :=
  ∑ j : Fin 1 → Fin n,
    (transferredPrediction X g b D o (fun v => F v j*G v j) V -
      transferredPrediction X g b D o (fun v => F v j) V *
        transferredPrediction X g b D o (fun v => G v j) V)

theorem outputRadius_one (b : ℝ) : spinOutputRadius 1 b = spinRadius 1 b := by
  unfold spinOutputRadius
  have h : ⌈(1:ℝ)/2⌉₊ = 1 := by
    apply (Nat.ceil_eq_iff (by norm_num : (1:ℕ) ≠ 0)).2
    norm_num
  rw [h,one_mul]

/-- A bad output gives a zero auxiliary moment. -/
theorem nearPrediction_bad {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (o : Lattice)
    (F G : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (V : Config (X.Grp (i+1)) n)
    (hV : ¬ spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1))
      (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) V)) :
    nearPrediction X g b D o F G V = 0 := by
  unfold nearPrediction
  have he (f : (spinWindow o (spinRadius 1 (b i)) → Amb n) → ℝ) :
      transferredPrediction X g b D o f V = 0 := by
    have hV' : ¬ spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1))
        (spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))) V) := by
      rw [outputRadius_one]
      exact hV
    unfold transferredPrediction
    exact ite_eq_right hV'
  simp only [he,mul_zero,sub_zero,Finset.sum_const_zero]

/-- With the fixed-pole output recovered, the auxiliary prediction is an
ordinary integral on that chart. -/
theorem transferredPrediction_read {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (o : Lattice)
    (x : spinWindow o (spinRadius 1 (b i)))
    (Y : spinWindow ((g i).index o) (spinRadius 1 (b (i+1))))
    (hS : ∀ y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      (g i).index o+((spinAux L (spinRadius 1 (b i))).per 1).lift y ∈
        spinWindow ((g i).index o) (spinRadius 1 (b (i+1))))
    (V : Config (X.Grp (i+1)) n)
    (hV : spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1))
      (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) V)) :
    let P : PredictionPoint L (spinRadius 1 (b i)) n _ _ :=
      ⟨D,g i,o,x,Y,1,b (i+1),hS,spinRestrict (X.per (i+1)) _ V⟩
    D.outputAt P.pole P.coords = P.output →
    ∀ f : (spinWindow o (spinRadius 1 (b i)) → Amb n) → ℝ,
      transferredPrediction X g b D o f V =
        ∫ z, f (ambientConfig (P.q z)) ∂P.law := by
  intro P hr f
  have hV' : spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1))
      (spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))) V) := by
    rw [outputRadius_one]
    exact hV
  unfold transferredPrediction
  rw [ite_eq_left hV']
  change D.predict (g i) (fun q => f (fun x => q (inputLabel (g i) o x.1)))
    P.output = _
  rw [predict_with_reduced_potential D (g i) _ P.output P.pole P.coords hr]
  rfl

/-- Contracting the scalar first and mixed moments yields the full vector
covariance for every recovered good output. -/
theorem nearPrediction_read {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (o : Lattice)
    (x : spinWindow o (spinRadius 1 (b i)))
    (Y : spinWindow ((g i).index o) (spinRadius 1 (b (i+1))))
    (hS : ∀ y : (spinAux L (spinRadius 1 (b i))).Grp 1,
      (g i).index o+((spinAux L (spinRadius 1 (b i))).per 1).lift y ∈
        spinWindow ((g i).index o) (spinRadius 1 (b (i+1))))
    (V : Config (X.Grp (i+1)) n)
    (hV : spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1))
      (spinWindow ((g i).index o) (spinRadius 1 (b (i+1)))) V))
    (hσ : 0 < D.σ) (hclip : |spinNoise D.b| * (2*D.σ^20) ≤ 1/2)
    (F G : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (hF : SpinCOne F) (hG : SpinCOne G)
    (hB : ∀ q, ‖F (ambientConfig q)‖ ≤ 1 ∧ ‖G (ambientConfig q)‖ ≤ 1) :
    let P : PredictionPoint L (spinRadius 1 (b i)) n _ _ :=
      ⟨D,g i,o,x,Y,1,b (i+1),hS,spinRestrict (X.per (i+1)) _ V⟩
    IsProbabilityMeasure P.law → D.outputAt P.pole P.coords = P.output →
    nearPrediction X g b D o F G V =
      spinContractedCovariance P.law (fun z => F (ambientConfig (P.q z)))
        (fun z => G (ambientConfig (P.q z))) := by
  intro P hμ hrecover
  let : IsProbabilityMeasure P.law := hμ
  let f := fun z => F (ambientConfig (P.q z))
  let h := fun z => G (ambientConfig (P.q z))
  have hq : Continuous (P.q) := continuous_pi fun y =>
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (point_readout_continuous P hσ hclip y)
  have hf : StronglyMeasurable f :=
    ((continuous_config hF).comp hq).stronglyMeasurable
  have hh : StronglyMeasurable h :=
    ((continuous_config hG).comp hq).stronglyMeasurable
  have hfLp : MemLp f 2 P.law := MemLp.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun z => (hB (P.q z)).1)
  have hhLp : MemLp h 2 P.law := MemLp.of_bound hh.aestronglyMeasurable 1
    (ae_of_all _ fun z => (hB (P.q z)).2)
  have hread := transferredPrediction_read X g b D o x Y hS V hV hrecover
  change nearPrediction X g b D o F G V = spinContractedCovariance P.law f h
  rw [contracted_components P.law f h hfLp hhLp]
  unfold nearPrediction
  apply Finset.sum_congr rfl
  intro j _
  let E : Tensor n 1 →L[ℝ] ℝ := EuclideanSpace.proj j
  have h₁ : MemLp (fun z => f z j) 2 P.law := E.comp_memLp' hfLp
  have h₂ : MemLp (fun z => h z j) 2 P.law := E.comp_memLp' hhLp
  rw [scalar_covariance_eq P.law _ _ (h₁.integrable (by norm_num))
    (h₂.integrable (by norm_num)) (h₁.integrable_mul h₂)]
  rw [hread (fun v => F v j*G v j),hread (fun v => F v j),hread (fun v => G v j)]

end SigmaModel.SpinCovarianceProof
