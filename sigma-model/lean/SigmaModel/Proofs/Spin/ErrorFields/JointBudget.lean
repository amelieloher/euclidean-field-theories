module

public import SigmaModel.Proofs.Spin.ErrorFields.JointMoments

/-! Chord moment budgets for both levels of the actual joint law, L3582. -/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal

theorem joint_probability {n i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n)
    (hX : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k) :
    IsProbabilityMeasure (X.spinJoint (n := n) g b β i) := by
  let : IsProbabilityMeasure (X.locMarginal (n := n) g b β (i+1)) :=
    (LocHistoryMarginals.proof n hn g Ag b β (i+1) X hX hr).2 ⟨i+1,by omega⟩ |>.2.2.1
  let : ProbabilityTheory.IsMarkovKernel (LocHistoryProof.bayesKernel (n := n) X g b β i) :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag (by omega) hr i (by omega)
  rw [← (joint_swap (β := β) hn hX hr).map_eq]
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance

theorem joint_chord_budget {n i : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hX : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (p q : ℝ≥0) (hpq : p ≤ q) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : 0 < b i) (hb' : 0 < b (i+1)) (hB : 0 < B i)
    (hBcomp : b i/2 ≤ B i) (hbcomp : b i/2 ≤ b (i+1))
    (hsp : ∀ k ∈ ({i,i+1} : Finset ℕ), ∀ x (d : Fin 2),
      eLpNorm (fun v : Config (X.Grp k) n =>
        (v ((X.per k).proj (x+unitStep d)) : Amb n)-v ((X.per k).proj x))
        (q : ℝ≥0∞) (X.locMarginal g b β k) ≤ ENNReal.ofReal (A*spinNoise (b k)))
    (hpar : ∀ o, SpinLpLe (X.spinJoint (n := n) g b β i) q
      (fun v => (v.1 ((X.per i).proj o) : Amb n)-v.2 ((X.per (i+1)).proj ((g i).index o)))
      (C/Real.sqrt (B i))) :
    let μ := X.spinJoint (n := n) g b β i
    let W := 2*(A+C)
    (∀ x (d : Fin 2), eLpNorm (fun v : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      (v.1 ((X.per i).proj (x+unitStep d)) : Amb n)-v.1 ((X.per i).proj x))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (W*spinNoise (b i))) ∧
    (∀ x (d : Fin 2), eLpNorm (fun v : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      (v.2 ((X.per (i+1)).proj (x+unitStep d)) : Amb n)-v.2 ((X.per (i+1)).proj x))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (W*spinNoise (b i))) ∧
    (∀ o, SpinLpLe μ p
      (fun v => (v.1 ((X.per i).proj o) : Amb n)-v.2 ((X.per (i+1)).proj ((g i).index o)))
      (W*spinNoise (b i))) := by
  intro μ W
  let : IsProbabilityMeasure μ := joint_probability hn hX hr
  obtain ⟨hfst,hsnd⟩ := joint_marginals (β := β) hn hX hr
  have hnoise (s : ℝ) (hs : 0 < s) (hc : b i/2 ≤ s) :
      spinNoise s ≤ 2*spinNoise (b i) := by
    have hh : Real.sqrt (b i) ≤ 2*Real.sqrt s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2*Real.sqrt s)]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt hs.le]
    unfold spinNoise
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hs) (Real.sqrt_pos.mpr hb)).2
    simpa only [one_mul] using hh
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hg := (noise_pos hb).le
  have hmono {E : Type} [NormedAddCommGroup E] {f : Config (X.Grp i) n ×
      Config (X.Grp (i+1)) n → E} (_hf : StronglyMeasurable f) :
      eLpNorm f (p : ℝ≥0∞) μ ≤ eLpNorm f (q : ℝ≥0∞) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpq : (p : ℝ≥0∞) ≤ q)
  refine ⟨?_,?_,?_⟩
  · intro x d
    let f := fun v : Config (X.Grp i) n =>
      (v ((X.per i).proj (x+unitStep d)) : Amb n)-v ((X.per i).proj x)
    have hf : StronglyMeasurable f := Continuous.stronglyMeasurable (by fun_prop)
    refine (hmono (hf.comp_measurable measurable_fst)).trans ?_
    rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hfst]
    exact (hsp i (by simp) x d).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) hg))
  · intro x d
    let f := fun v : Config (X.Grp (i+1)) n =>
      (v ((X.per (i+1)).proj (x+unitStep d)) : Amb n)-v ((X.per (i+1)).proj x)
    have hf : StronglyMeasurable f := Continuous.stronglyMeasurable (by fun_prop)
    refine (hmono (hf.comp_measurable measurable_snd)).trans ?_
    rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hsnd]
    refine (hsp (i+1) (by simp) x d).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ A*(2*spinNoise (b i)) := mul_le_mul_of_nonneg_left (hnoise _ hb' hbcomp) hA
      _ ≤ _ := by dsimp [W]; nlinarith [mul_nonneg hC hg]
  · intro o
    obtain ⟨hf,hf'⟩ := hpar o
    refine ⟨hf,(hmono hf).trans (hf'.trans (ENNReal.ofReal_le_ofReal ?_))⟩
    rw [div_eq_mul_inv]
    calc
      _ ≤ C*(2*spinNoise (b i)) := mul_le_mul_of_nonneg_left (hnoise _ hB hBcomp) hC
      _ ≤ _ := by dsimp [W]; nlinarith [mul_nonneg hA hg]

end SigmaModel.SpinErrorFieldsBounds
