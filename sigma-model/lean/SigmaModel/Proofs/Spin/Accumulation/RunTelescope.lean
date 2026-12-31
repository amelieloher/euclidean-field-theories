module

public import SigmaModel.Proofs.Spin.Accumulation.Step
public import SigmaModel.Proofs.Spin.Accumulation.ScaleBudget
public import SigmaModel.Proofs.Spin.SameAncestor.RankOne

/-! Applying the conditional variance telescope to a full admitted prefix, L3747–L3755. -/

public section

namespace SigmaModel.SpinAccumulation

open MeasureTheory ProbabilityTheory SpinPredictionBounds SpinSameAncestor
open scoped ENNReal NNReal

noncomputable section

variable {n L j m : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β M₀ : ℝ}
  {X : TorusChain} {D : SpinPredictionData n 1 g b 0}

@[expose] def levelEnergy (D : SpinPredictionData n 1 g b 0) (X : TorusChain)
    (β : ℝ) (u : Lattice →₀ ℝ) (s : ℝ) (i : ℕ) : ℝ :=
  ∫ q, ‖predSum D X u s i q‖^2 ∂X.locMarginal g b β (0+i)

@[expose] def weightedCov (D : SpinPredictionData n 1 g b 0) (X : TorusChain)
    (β : ℝ) (u : Lattice →₀ ℝ) (s : ℝ) (i : ℕ) : ℝ :=
  spinQuadratic (fun x y => (D.amplitude i x/s)*(D.amplitude i y/s)*
    spinConditionalCov X g b β
      (fun q => spinRankOne (D.eval (X.per (0+i)) i x q))
      (fun q => spinRankOne (D.eval (X.per (0+i)) i y q))) u

private theorem level_telescope {C : ℕ → Lattice → Lattice → ℝ} {A M : ℝ} {d : ℕ}
    {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hA : 0 ≤ A)
    (s : PrefixScales n L j m b B β M₀)
    (hX : X.IsCompatible g m) (hr : ∀ i < m, (g i).IsRegular Ag ∧ 0 < b i)
    (ht : SpinPredictionTests C B m A d D)
    (hmom : SpinPredictionMoments C B m β 2 M A X D)
    (w : ℝ) (hw : ∀ i ≤ m, ∀ x, |D.amplitude i x/w| ≤ 2*baseline n B j i)
    (u : Lattice →₀ ℝ) (i : ℕ) (hi : i < m) :
    |levelEnergy D X β u w i-levelEnergy D X β u w (i+1)-weightedCov D X β u w i|
      ≤ 8*mass u^2*A^2*(baseline n B j i^2*(b i)^(-M)) := by
  let π := LocHistoryProof.bayesKernel (n := n) X g b β (0+i)
  let μ := X.locMarginal (n := n) g b β (0+i+1)
  let ν := X.locMarginal (n := n) g b β (0+i)
  have hi' : 0+i < m := by omega
  let : IsMarkovKernel π := LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag
    (by omega) hr (0+i) hi'
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g Ag b β m X hX hr).2
    ⟨0+i+1,by omega⟩ |>.2.2.1
  have hp := baseline_pos s hn hL hi.le
  have hp' := baseline_pos s hn hL (by omega : i+1 ≤ m)
  have hbound := predSum_bounded (X := X) ht hA hi.le u w (2*baseline n B j i)
    (by positivity) (fun x _ => hw i hi.le x)
  have hbound' := predSum_bounded (X := X) ht hA (by omega : i+1 ≤ m) u w
    (2*baseline n B j (i+1)) (by positivity) (fun x _ => hw (i+1) (by omega) x)
  let K := mass u*(2*baseline n B j i)*A
  have hK : 0 ≤ K := by dsimp [K]; positivity [mass_nonneg u]
  let f : boundedTests (Config (X.Grp (0+i)) n) (Tensor n 1) :=
    ⟨predSum D X u w i,hbound.1,K,hK,hbound.2⟩
  have hbn (q : Config (X.Grp (0+i+1)) n) : ‖predSum D X u w (i+1) q‖ ≤ K := by
    refine (hbound'.2 q).trans ?_
    dsimp [K]
    have hm := mass_nonneg u
    gcongr
    exact baseline_anti s hn hL (i := i) (k := i+1) (Nat.le_succ _) (by omega)
  let f' : boundedTests (Config (X.Grp (0+i+1)) n) (Tensor n 1) :=
    ⟨predSum D X u w (i+1),hbound'.1,K,hK,hbn⟩
  have hπ (V : Config (X.Grp (0+i+1)) n) : π V = X.locBelow g b β (0+i) V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr (0+i) hi' V
  have hdef := predSum_mean_error (X := X) ht hmom (U := fun i => 2*baseline n B j i)
    hi u w hA (by simpa using (s.mean.b_pos hi.le).le) (fun x _ => hw i hi.le x)
    (fun V => hπ V ▸ (inferInstance : IsProbabilityMeasure (π V)))
  have hdef' : SpinLpLe μ 2 ((kernelMap π f).val-f'.val) (K*(b (0+i))^(-M)) := by
    change SpinLpLe μ 2 (fun V => (∫ q, f.val q ∂π V)-f'.val V) _
    simp_rw [hπ]
    exact hdef
  have hν := bayes_input_marginal (β := β) hn hX hr ⟨0+i,hi'⟩
  have h := weighted_variance_step μ π ν hν f f' hK
    (mul_nonneg hK (Real.rpow_nonneg (by simpa using (s.mean.b_pos hi.le).le) _))
    hbound.2 hbn hdef'
  have hcov := weighted_covariance_identity (β := β) (D := D) hn hr hX hi' u w A hA
    (fun x => eval_measurable _ _ _ (ht i (by omega) x).2.2.2.1)
    (fun x q => ((ht i (by omega) x).2.2.2.2.2.2.2 _).1)
  rw [hcov] at h
  change _ ≤ _
  refine h.trans_eq ?_
  simp only [K,Nat.zero_add]
  ring

theorem full_telescope {C : ℕ → Lattice → Lattice → ℝ} {A M : ℝ} {d : ℕ}
    {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hA : 0 ≤ A)
    (s : PrefixScales n L j m b B β M₀)
    (hX : X.IsCompatible g m) (hr : ∀ i < m, (g i).IsRegular Ag ∧ 0 < b i)
    (ht : SpinPredictionTests C B m A d D)
    (hmom : SpinPredictionMoments C B m β 2 M A X D)
    (w : ℝ) (hw : ∀ i ≤ m, ∀ x, |D.amplitude i x/w| ≤ 2*baseline n B j i)
    (u : Lattice →₀ ℝ) :
    |levelEnergy D X β u w 0-levelEnergy D X β u w m-
      ∑ i ∈ Finset.range m, weightedCov D X β u w i| ≤
      8*mass u^2*A^2*∑ i ∈ Finset.range m, baseline n B j i^2*(b i)^(-M) := by
  rw [Finset.mul_sum]
  exact sum_telescope _ _ _ _ (level_telescope hn hL hA s hX hr ht hmom w hw u)

theorem initial_energy {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {d : ℕ}
    (ht : SpinPredictionTests C B m A d D)
    (u : Lattice →₀ ℝ) (w : ℝ) :
    levelEnergy D X β u w 0 = w⁻¹^2 *
      ∫ q, ‖spinVarianceVector (X.per 0) u q‖^2 ∂X.locMarginal (n := n) g b β 0 := by
  unfold levelEnergy
  have hbase (x : Lattice) (q : Config (X.Grp 0) n) :
      D.eval (X.per 0) 0 x q = CostAngleChord.degreeOneIso n (q ((X.per 0).proj x) : Amb n) := by
    let y : spinPredWindow g b 0 0 x := ⟨x, spinWindow_centre _ _⟩
    rw [SpinPredictionData.eval, (ht 0 (by omega) x).2.2.1 rfl _ y rfl]
    exact CostAngleChord.harmonic_one_eq n _
  have he (q : Config (X.Grp 0) n) :
      predSum D X u w 0 q = w⁻¹ • CostAngleChord.degreeOneIso n
        (spinVarianceVector (X.per 0) u q) := by
    unfold predSum spinVarianceVector
    simp only [hbase,SpinPredictionData.amplitude,Finset.range_zero,Finset.prod_empty,
      one_div,Finsupp.sum,map_sum,map_smul,Finset.smul_sum,smul_smul,mul_comm]
  simp_rw [he,norm_smul,LinearIsometryEquiv.norm_map,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [integral_const_mul]

end

end SigmaModel.SpinAccumulation
