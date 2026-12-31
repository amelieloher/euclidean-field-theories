module

public import SigmaModel.Proofs.Spin.SameAncestor.LinearMoments
public import SigmaModel.Proofs.Spin.SameAncestor.PointReadout
public import SigmaModel.Proofs.Spin.Prediction.Bayes

/-! L3729–L3736: the normalized prediction remainder of a common-ancestor
signed array has the same L² budget as the individual tests. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory ProbabilityTheory SpinPredictionBounds
open scoped ENNReal NNReal

/-- At a common ancestor, the companion in the prediction moment statement
is precisely the mass-restored row on the common window. -/
theorem common_remainder_lp {n i j : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {β M A' : ℝ} {X : TorusChain} {C : ℕ → Lattice → Lattice → ℝ}
    (D : SpinPredictionData n 1 g b 0) (hMom : SpinPredictionMoments C B j β 2 M A' X D)
    (hi : i ≤ j) (o : Lattice) (u : Lattice →₀ ℝ)
    (hu : u.sum (fun _ a => |a|) ≤ 1)
    (hAnc : ∀ x ∈ u.support, ancestor g 0 x i = o)
    (Y : spinWindow o (spinRadius 1 (b (0+i)))) (hY : Y.1 = o)
    (A : ℝ) (hA : 0 ≤ A) (hA' : A' ≤ A) (hg : 0 ≤ spinNoise (b (0+i))) :
    let T := X.per (0+i)
    let S := spinWindow o (spinRadius 1 (b (0+i)))
    let μ := X.locMarginal (n := n) g b β (0+i)
    let F := fun q => u.sum (fun x a => a • D.eval T i x q)
    let G := fun q => u.sum (fun x a => a • spinLinear 1
      (spinSharp Y (spinRadius 1 (b (0+i))) (predChain g C 0 i x))
      (ambientConfig (spinRestrict T S q)))
    SpinLpLe μ 2 (F-G) (A*spinNoise (b (0+i))^3) := by
  classical
  intro T S μ F G
  have hrem (x : Lattice) (hx : x ∈ u.support) :
      SpinLpLe μ 2 (fun q => D.eval T i x q - spinLinear 1
        (spinSharp Y (spinRadius 1 (b (0+i))) (predChain g C 0 i x))
        (ambientConfig (spinRestrict T S q))) (A*spinNoise (b (0+i))^3) := by
    have ho := hAnc x hx
    subst o
    have hm := (hMom i (by simpa using hi) x).2.2.1 Y hY
    exact ⟨hm.1.1,hm.1.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hA' (pow_nonneg hg 3)))⟩
  have h := spinLpLe_sum μ (p := 2) (by norm_num) u.support u
    (fun x q => D.eval T i x q - spinLinear 1
      (spinSharp Y (spinRadius 1 (b (0+i))) (predChain g C 0 i x))
      (ambientConfig (spinRestrict T S q)))
    (fun _ => A*spinNoise (b (0+i))^3) (fun _ _ => by positivity) hrem
  have he : (fun q => ∑ x ∈ u.support, u x • (D.eval T i x q - spinLinear 1
      (spinSharp Y (spinRadius 1 (b (0+i))) (predChain g C 0 i x))
        (ambientConfig (spinRestrict T S q)))) = F-G := by
    funext q
    simp only [F,G,Finsupp.sum,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]
  rw [he] at h
  refine ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) hu

/-- The one-level prediction remainder lifts to the adjacent Bayes law. -/
theorem remainder_joint_norm {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {A : ℕ → ℝ} {β : ℝ} {b : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J)
    {E : Type} [NormedAddCommGroup E] (f : Config (X.Grp i) n → E)
    (C : ℝ) (_hC : 0 ≤ C) (hf : SpinLpLe (X.locMarginal g b β i) 2 f C) :
    let ν := X.locMarginal (n := n) g b β (i+1)
    let K := LocHistoryProof.bayesKernel (n := n) X g b β i
    MemLp (fun z : Config (X.Grp (i+1)) n × Config (X.Grp i) n => f z.2) 2 (ν ⊗ₘ K) ∧
      eLpNorm (fun z : Config (X.Grp (i+1)) n × Config (X.Grp i) n => f z.2) 2 (ν ⊗ₘ K)
        ≤ ENNReal.ofReal C := by
  intro ν K
  have hmap : MeasurePreserving Prod.snd (ν ⊗ₘ K) (X.locMarginal g b β i) :=
    ⟨measurable_snd,bayes_input_marginal hn hcomp hr i⟩
  have h : MemLp f 2 (X.locMarginal g b β i) := by
    rw [memLp_iff]
    exact hf.2.trans_lt ENNReal.ofReal_lt_top
  exact ⟨h.comp_measurePreserving hmap,
    (eLpNorm_comp_measurePreserving hf.1.aestronglyMeasurable hmap).le.trans hf.2⟩

end SigmaModel.SpinSameAncestor
