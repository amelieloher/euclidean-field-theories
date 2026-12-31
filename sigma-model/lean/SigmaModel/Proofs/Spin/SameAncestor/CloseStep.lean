module

public import SigmaModel.Proofs.Spin.SameAncestor.Assembly
public import SigmaModel.Proofs.Spin.SameAncestor.PredictionRemainder
public import SigmaModel.Proofs.Spin.SameAncestor.SumCovariance

/-! L3729–L3738: assemble the actual normalized prediction covariance
from the realized companion estimate and the folded Gaussian leading term. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory ProbabilityTheory SpinPredictionBounds
open scoped ENNReal NNReal

/-- Finish one common-ancestor covariance estimate from the companion
variance and its leading term. -/
theorem close_common_step {n i j : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {β M A' : ℝ} {X : TorusChain} {C : ℕ → Lattice → Lattice → ℝ}
    {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hcomp : X.IsCompatible g (0+i+1))
    (hr : ∀ k < 0+i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (D : SpinPredictionData n 1 g b 0) {d : ℕ}
    (hTest : SpinPredictionTests C B j A' d D) (hMom : SpinPredictionMoments C B j β 2 M A' X D)
    (hi : i ≤ j) (o : Lattice) (u : Lattice →₀ ℝ)
    (hu : u.sum (fun _ a => |a|) ≤ 1)
    (hAnc : ∀ x ∈ u.support, ancestor g 0 x i = o)
    (Y : spinWindow o (spinRadius 1 (b (0+i)))) (hY : Y.1 = o)
    (c K lead : ℝ) (hK : 1 ≤ K) (hA' : A' ≤ K)
    (hg : 0 ≤ spinNoise (b (0+i))) (hg₁ : spinNoise (b (0+i)) ≤ 1) :
    let δ := spinCommonDelta g C c i o u
    let T := X.per (0+i)
    let S := spinWindow o (spinRadius 1 (b (0+i)))
    let ν := X.locMarginal (n := n) g b β (0+i+1)
    let π := LocHistoryProof.bayesKernel (n := n) X g b β (0+i)
    let F := fun x => D.eval T i x
    let G := fun q => u.sum (fun x a => a • spinLinear 1
      (spinSharp Y (spinRadius 1 (b (0+i))) (predChain g C 0 i x))
        (ambientConfig (spinRestrict T S q)))
    let g₀ := spinNoise (b (0+i))
    0 ≤ δ → δ ≤ K →
    StronglyMeasurable G → (∀ q, ‖G q‖ ≤ K) →
    lead ≤ K*g₀^2*δ^2 →
    |(∫ V, spinContractedCovariance (π V) G G ∂ν)-lead| ≤ K*(g₀^4*δ^2+g₀^5) →
    |lead-((n : ℝ)-1)*g₀^2*
      (u.sum (fun x a => u.sum (fun y b => a*b*spinPeriodCov (X.per 0) g C (0+i) x y)))| ≤ K*g₀^5 →
    |u.sum (fun x a => u.sum (fun y a' => a*a'*spinCovError X g b β C
        (fun x q => spinRankOne (F x q)) x y))| ≤
      (26*K^2)*(g₀^4*δ+g₀^5) := by
  classical
  intro δ T S ν π F G g₀ hδ hδK hG hGB hLead hComp hCompare
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g Ag b β (0+i+1) X hcomp hr).2
      ⟨0+i+1,by omega⟩ |>.2.2.1
  let : IsMarkovKernel π := LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag
    (by omega) hr (0+i) (by omega)
  have hπ (V : Config (X.Grp (0+i+1)) n) : π V = X.locBelow g b β (0+i) V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr (0+i) (by omega) V
  let Fsum := fun q => u.sum (fun x a => a • F x q)
  let N := Fsum-G
  have hRem := common_remainder_lp D hMom hi o u hu hAnc Y hY K (by linarith) hA' hg
  have hN := remainder_joint_norm hn hcomp hr ⟨0+i,by omega⟩ N (K*g₀^3)
    (by positivity) hRem
  have hGmem : MemLp (fun z : Config (X.Grp (0+i+1)) n × Config (X.Grp (0+i)) n => G z.2)
      2 (ν ⊗ₘ π) :=
    MemLp.of_bound (hG.comp_measurable measurable_snd).aestronglyMeasurable K
      (ae_of_all _ fun z => hGB z.2)
  have hV := assemble_signed_variance ν π (fun z => G z.2) (fun z => N z.2)
    hGmem hN.1 g₀ δ K lead hg hg₁ hδ hK hδK hLead hComp hN.2
  have hsum : (fun q => G q+N q) = Fsum := by
    funext q
    dsimp [N]
    abel
  change |(∫ V, spinContractedCovariance (π V) (fun q => G q+N q)
      (fun q => G q+N q) ∂ν)-lead| ≤ _ at hV
  rw [hsum] at hV
  have hb (x : Lattice) (hx : x ∈ u.support) (q) : ‖F x q‖ ≤ K :=
    (((hTest i (by simpa using hi) x).2.2.2.2.2.2.2 _).1).trans hA'
  have hf (x : Lattice) (hx : x ∈ u.support) : StronglyMeasurable (F x) := by
    have h := (hTest i (by simpa using hi) x).2.2.2.1
    exact ((continuous_config h).comp (show Continuous (spinRestrict T (spinPredWindow g b 0 i x)
      (n := n)) from continuous_pi fun y => continuous_apply _)).stronglyMeasurable
  have he := spin_covariance_sum ν π u F K (by linarith) hf hb
  rw [he] at hV
  simp_rw [hπ] at hV
  change |u.sum (fun x a => u.sum (fun y a' => a*a'*
    spinConditionalCov X g b β (fun q => spinRankOne (F x q))
      (fun q => spinRankOne (F y q))))-lead| ≤ _ at hV
  let U := u.sum (fun x a => u.sum (fun y a' => a*a'*
    spinConditionalCov X g b β (fun q => spinRankOne (F x q)) (fun q => spinRankOne (F y q))))
  let L := ((n : ℝ)-1)*g₀^2*
    (u.sum (fun x a => u.sum (fun y b => a*b*spinPeriodCov (X.per 0) g C (0+i) x y)))
  have hE : u.sum (fun x a => u.sum (fun y a' => a*a'*
      spinCovError X g b β C (fun x q => spinRankOne (F x q)) x y)) = U-L := by
    simp only [U,L,spinCovError,Finsupp.sum,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hE,show U-L = (U-lead)+(lead-L) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hV hCompare).trans ?_)
  have h := mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by decide : 2 ≠ 0))
    (pow_nonneg hg 5)
  nlinarith only [h,show 0 ≤ K^2*g₀^4*δ by positivity]

theorem close_common_step_at {n i j : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {β M A' : ℝ} {X : TorusChain} {C : ℕ → Lattice → Lattice → ℝ}
    {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hcomp : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (D : SpinPredictionData n 1 g b 0) {d : ℕ}
    (hTest : SpinPredictionTests C B j A' d D) (hMom : SpinPredictionMoments C B j β 2 M A' X D)
    (hi : i ≤ j) (o : Lattice) (u : Lattice →₀ ℝ)
    (hu : u.sum (fun _ a => |a|) ≤ 1)
    (hAnc : ∀ x ∈ u.support, ancestor g 0 x i = o)
    (Y : spinWindow o (spinRadius 1 (b i))) (hY : Y.1 = o)
    (c K lead : ℝ) (hK : 1 ≤ K) (hA' : A' ≤ K)
    (hg : 0 ≤ spinNoise (b i)) (hg₁ : spinNoise (b i) ≤ 1) :
    let δ := spinCommonDelta g C c i o u
    let T := X.per i
    let S := spinWindow o (spinRadius 1 (b i))
    let ν := X.locMarginal (n := n) g b β (i+1)
    let π := LocHistoryProof.bayesKernel (n := n) X g b β i
    let F := fun x => D.eval T i x
    let G := fun q => u.sum (fun x a => a • spinLinear 1
      (spinSharp Y (spinRadius 1 (b i)) (predChain g C 0 i x))
        (ambientConfig (spinRestrict T S q)))
    let g₀ := spinNoise (b i)
    0 ≤ δ → δ ≤ K →
    StronglyMeasurable G → (∀ q, ‖G q‖ ≤ K) →
    lead ≤ K*g₀^2*δ^2 →
    |(∫ V, spinContractedCovariance (π V) G G ∂ν)-lead| ≤ K*(g₀^4*δ^2+g₀^5) →
    |lead-((n : ℝ)-1)*g₀^2*
      (u.sum (fun x a => u.sum (fun y b => a*b*spinPeriodCov (X.per 0) g C i x y)))| ≤ K*g₀^5 →
    |u.sum (fun x a => u.sum (fun y a' => a*a'*spinCovError X g b β C
        (fun x q => spinRankOne (F x q)) x y))| ≤
      (26*K^2)*(g₀^4*δ+g₀^5) := by
  have h := @close_common_step n i j g b B β M A' X C Ag hn
    (by simpa only [Nat.zero_add] using hcomp) (by simpa only [Nat.zero_add] using hr)
    D d hTest hMom hi o u hu hAnc
  rw [Nat.zero_add] at h
  exact h Y hY c K lead hK hA' hg hg₁

end SigmaModel.SpinSameAncestor
