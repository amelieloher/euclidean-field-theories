module

public import SigmaModel.Proofs.Spin.Covariance.ActualTransfer
public import SigmaModel.Proofs.Spin.Covariance.AssemblyBounds
public import SigmaModel.Proofs.Spin.Prediction.LiftedMoments
public import SigmaModel.Proofs.Spin.Contraction.FixedPole

/-! L3673–L3676. Transfer two vector readouts and each component product
on the common window, then contract the conditional covariance. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory Bg SpinPredictionBounds SpinContraction
open scoped ENNReal

/-- An auxiliary expectation of a bounded scalar is bounded even before
the good-output condition is imposed. -/
theorem transferredPrediction_bound {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (o : Lattice)
    (f : (spinWindow o (spinRadius 1 (b i)) → Amb n) → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (hf : ∀ q, |f (ambientConfig q)| ≤ A) (V : Config (X.Grp (i+1)) n) :
    |transferredPrediction X g b D o f V| ≤ A := by
  unfold transferredPrediction
  split
  · rename_i hV
    let v := SpinAuxiliary.pullOutput (L := L) (r := spinRadius 1 (b i))
      (X.per (i+1)) ((g i).index o) V
    let μ := spinChartLaw (spinCovCoords n D.ops.cov) (D.mean v) (D.potential (g i) v)
    let q := fun z : Src L (spinRadius 1 (b i)) n => fun x : spinWindow o (spinRadius 1 (b i)) =>
      spinChartReadAmbient (SpinAuxiliary.pole (L := L) (r := spinRadius 1 (b i)) v)
        (spinNoise D.b) D.σ z (inputLabel (g i) o x.1)
    let : IsZeroOrProbabilityMeasure μ := by dsimp [μ,spinChartLaw]; infer_instance
    change |∫ z, f (ambientConfig (q z)) ∂μ| ≤ A
    have h : ‖∫ z, f (ambientConfig (q z)) ∂μ‖ ≤ A * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all μ fun z => by
        exact hf (q z))
    have hmass : μ.real Set.univ ≤ 1 := by
      rcases eq_zero_or_isProbabilityMeasure μ with hμ | hμ
      · simp [hμ]
      · simp
    exact h.trans (mul_le_of_le_one_right hA hmass)
  · simpa using hA

/-- The three scalar predictions for each component are strongly measurable;
their contracted difference is close to the expected Bayes covariance. -/
theorem near_transfer_covariance {L n i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {D : SpinAuxiliary L (spinRadius 1 (b i)) n} {Cd c M : ℝ}
    (H : StepCovarianceTransfer X g b β D Cd c M)
    (hCd : 0 ≤ Cd) (hb : 0 < b i)
    (μ : Measure (Config (X.Grp (i+1)) n)) [IsProbabilityMeasure μ]
    (π : Kernel (Config (X.Grp (i+1)) n) (Config (X.Grp i) n)) [IsMarkovKernel π]
    (hμ : μ = X.locMarginal g b β (i+1)) (hπ : π = LocHistoryProof.bayesKernel X g b β i)
    (o : Lattice)
    (F G : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (hF : SpinCOne F) (hG : SpinCOne G)
    (hB : ∀ q, ‖F (ambientConfig q)‖ ≤ 1 ∧ ‖G (ambientConfig q)‖ ≤ 1)
    (K : ℝ) (hK : 0 ≤ K)
    (hD : ∀ q y, spinSiteDeriv F q y ≤ ENNReal.ofReal K ∧
      spinSiteDeriv G q y ≤ ENNReal.ofReal K) :
    let S := spinWindow o (spinRadius 1 (b i))
    let f := fun v : Config (X.Grp i) n => F (ambientConfig (spinRestrict (X.per i) S v))
    let h := fun v : Config (X.Grp i) n => G (ambientConfig (spinRestrict (X.per i) S v))
    let Q := fun V => ∑ j : Fin 1 → Fin n,
      (transferredPrediction X g b D o (fun v => F v j * G v j) V -
        transferredPrediction X g b D o (fun v => F v j) V *
          transferredPrediction X g b D o (fun v => G v j) V)
    StronglyMeasurable Q ∧ Integrable Q μ ∧
    |(∫ V, spinContractedCovariance (π V) f h ∂μ) - ∫ V, Q V ∂μ| ≤
      (Fintype.card (Fin 1 → Fin n) : ℝ)*(3+4*K)*Cd*(b i)^(-M) := by
  intro S f h Q
  subst hμ
  subst hπ
  let μ := X.locMarginal (n := n) g b β (i+1)
  let π := LocHistoryProof.bayesKernel (n := n) X g b β i
  let m : S → ℝ := fun _ => K
  let m' : S → ℝ := fun _ => 2*K
  have hsup : sSup (insert 0 (Set.range m)) ≤ K := by
    apply csSup_le (by simp)
    rintro z (hz | ⟨y,rfl⟩)
    · simpa [hz] using hK
    · exact le_rfl
  have hsupp : sSup (insert 0 (Set.range m')) ≤ 2*K := by
    apply csSup_le (by simp)
    rintro z (hz | ⟨y,rfl⟩)
    · simpa [hz] using mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hK
    · exact le_rfl
  have hf : StronglyMeasurable f := (continuous_config hF).stronglyMeasurable.comp_measurable
    (lift_measurePreserving (X.per i) S (X.locMarginal (n := n) g b β i)).measurable
  have hh : StronglyMeasurable h := (continuous_config hG).stronglyMeasurable.comp_measurable
    (lift_measurePreserving (X.per i) S (X.locMarginal (n := n) g b β i)).measurable
  let e := Cd*(b i)^(-M)*(1+K)
  let e' := Cd*(b i)^(-M)*(1+2*K)
  have Hcomp (j : Fin 1 → Fin n) :
      let F₀ := fun v => F v j
      let G₀ := fun v => G v j
      let Q₁ := transferredPrediction X g b D o F₀
      let Q₂ := transferredPrediction X g b D o G₀
      let Q₃ := transferredPrediction X g b D o (fun v => F₀ v*G₀ v)
      StronglyMeasurable (fun V => Q₃ V-Q₁ V*Q₂ V) ∧
      (∀ V, |Q₃ V-Q₁ V*Q₂ V| ≤ 2) ∧
      |(∫ V, spinContractedCovariance (π V) (fun q => f q j) (fun q => h q j) ∂μ) -
        ∫ V, Q₃ V-Q₁ V*Q₂ V ∂μ| ≤ e'+2*e := by
    intro F₀ G₀ Q₁ Q₂ Q₃
    let E : Tensor n 1 →L[ℝ] ℝ := EuclideanSpace.proj j
    have hF₁ := component_cOne F hF j
    have hG₁ := component_cOne G hG j
    have hf0 (q) : |F₀ (ambientConfig q)| ≤ 1 :=
      (PiLp.norm_apply_le (F (ambientConfig q)) j).trans (hB q).1
    have hg0 (q) : |G₀ (ambientConfig q)| ≤ 1 :=
      (PiLp.norm_apply_le (G (ambientConfig q)) j).trans (hB q).2
    have hd₁ (q y) := (component_site_bound F hF q j y).trans (hD q y).1
    have hd₂ (q y) := (component_site_bound G hG q j y).trans (hD q y).2
    have hprod (q : Config S n) : |F₀ (ambientConfig q)*G₀ (ambientConfig q)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf0 q)).trans (hg0 q)
    obtain ⟨hQ₁,⟨U₁⟩⟩ := H.transfer o F₀ 1 m zero_le_one hF₁ hf0
      (fun q y => ⟨hK,hd₁ q y⟩)
    obtain ⟨hQ₂,⟨U₂⟩⟩ := H.transfer o G₀ 1 m zero_le_one hG₁ hg0
      (fun q y => ⟨hK,hd₂ q y⟩)
    obtain ⟨hQ₃,⟨U₃⟩⟩ := H.transfer o (fun v => F₀ v*G₀ v) 1 m' zero_le_one
      (product_cOne F₀ G₀ hF₁ hG₁) hprod (fun q y => ⟨by positivity,by
        simpa [m',two_mul] using product_site_bound F₀ G₀ hF₁ hG₁ q y 1 1 K K
          zero_le_one zero_le_one hK hK (hf0 q) (hg0 q) (hd₁ q y) (hd₂ q y)⟩)
    have hq₁ := transferredPrediction_bound X g b D o F₀ 1 zero_le_one hf0
    have hq₂ := transferredPrediction_bound X g b D o G₀ 1 zero_le_one hg0
    have hq₃ := transferredPrediction_bound X g b D o (fun v => F₀ v*G₀ v) 1 zero_le_one hprod
    have hsmall := mul_nonneg hCd (Real.rpow_nonneg hb.le (-M))
    have h₁ := (U₁.expectation 1 (E.continuous.comp_stronglyMeasurable hf) (fun q => hf0 _)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hsup _) hsmall)
    have h₂ := (U₂.expectation 1 (E.continuous.comp_stronglyMeasurable hh) (fun q => hg0 _)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hsup _) hsmall)
    have h₃ := (U₃.expectation 1 ((E.continuous.comp_stronglyMeasurable hf).mul
      (E.continuous.comp_stronglyMeasurable hh)) (fun q => hprod _)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hsupp _) hsmall)
    refine ⟨hQ₃.sub (hQ₁.mul hQ₂),fun V => (abs_sub _ _).trans ?_,?_⟩
    · rw [abs_mul]
      linarith [hq₃ V,(mul_le_of_le_one_left (abs_nonneg _) (hq₁ V)).trans (hq₂ V)]
    · have h := expected_covariance_moments μ π (fun q => f q j) (fun q => h q j)
        ((EuclideanSpace.proj j : Tensor n 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hf)
        ((EuclideanSpace.proj j : Tensor n 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hh)
        1 zero_le_one (fun _ => ⟨hf0 _,hg0 _⟩) Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃
        (fun V => ⟨hq₁ V,hq₂ V,by simpa using hq₃ V⟩) e e e' h₁ h₂ h₃
      exact h.trans_eq (by ring)
  have hqi (j : Fin 1 → Fin n) : Integrable (fun V =>
      transferredPrediction X g b D o (fun v => F v j*G v j) V -
        transferredPrediction X g b D o (fun v => F v j) V *
          transferredPrediction X g b D o (fun v => G v j) V) μ :=
    (integrable_const 2).mono' (Hcomp j).1.aestronglyMeasurable
      (ae_of_all _ fun V => (Hcomp j).2.1 V)
  refine ⟨?_,integrable_finsetSum _ (fun j _ => hqi j),?_⟩
  · have he : Q = ∑ j : Fin 1 → Fin n, fun V =>
        transferredPrediction X g b D o (fun v => F v j*G v j) V -
          transferredPrediction X g b D o (fun v => F v j) V *
            transferredPrediction X g b D o (fun v => G v j) V := by
      funext V
      simp [Q,Finset.sum_apply]
    rw [he]
    exact Finset.stronglyMeasurable_sum _ (fun j _ => (Hcomp j).1)
  have hci (j : Fin 1 → Fin n) : Integrable (fun V =>
      spinContractedCovariance (π V) (fun q => f q j) (fun q => h q j)) μ :=
    conditional_covariance_integrable μ π _ _ 1 zero_le_one
      ((EuclideanSpace.proj j : Tensor n 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hf)
      ((EuclideanSpace.proj j : Tensor n 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hh)
      (fun q => ⟨(PiLp.norm_apply_le (f q) j).trans (hB _).1,
        (PiLp.norm_apply_le (h q) j).trans (hB _).2⟩)
  have hfLp (V) := MemLp.of_bound (μ := π V) (p := 2) hf.aestronglyMeasurable 1
    (ae_of_all _ fun q => (hB (spinRestrict (X.per i) S q)).1)
  have hgLp (V) := MemLp.of_bound (μ := π V) (p := 2) hh.aestronglyMeasurable 1
    (ae_of_all _ fun q => (hB (spinRestrict (X.per i) S q)).2)
  have hcov (V) := contracted_components (π V) f h (hfLp V) (hgLp V)
  change |(∫ V, spinContractedCovariance (π V) f h ∂μ)-∫ V, Q V ∂μ| ≤ _
  simp_rw [hcov,Q]
  rw [integral_finsetSum _ (fun j _ => hci j),
    integral_finsetSum _ (fun j _ => hqi j),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 1 → Fin n, (e'+2*e) := Finset.sum_le_sum (fun j _ => (Hcomp j).2.2)
    _ = _ := by simp [nsmul_eq_mul,e,e']; ring

end SigmaModel.SpinCovarianceProof
