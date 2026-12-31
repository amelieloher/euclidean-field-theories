module

public import SigmaModel.Proofs.Pin.TensorResidual.CubeError
public import SigmaModel.Proofs.Pin.SourceDivergence.PhysicalAlgebra

/-! L4443–L4457. The output-only part of the source divergence is the same
reference on the entire output cube; only the joint error remains. -/

public section

namespace SigmaModel.PinTensorResidual

open Bg Filter LiftUncutSmoothProof LiftFlatScore
open scoped Matrix Topology RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem cube_along_split (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (hns : (n:ℝ) ≤ Real.log D.strength)
    (e : Sph n) (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)
    (z : D.InputCoord → ℝ) (α : LiftLabel (Coarse D) n)
    (B : LiftLabel (Coarse D) n → ℝ) :
    let V := D.chart.outputAt e w
    let q := D.chart.read V z
    liftAlong D.uncut B (jointDefect D α) q V =
      liftAlong D.uncut B (physicalError D α) q V +
      ∑ a, B a * liftBasisDeriv a (outputDefect D α) V := by
  intro V q
  obtain ⟨g,hg,he⟩ := physicalError_germ D hn hr hc hcC hl hupper hspec hns e w hw z α
  obtain ⟨f,hf,he'⟩ := outputDefect_germ D hn hr hc hcC hl hupper hspec hns e w hw α
  have hsplit : jointDefect D α = fun q V => physicalError D α q V + outputDefect D α V := by
    funext q V
    simp [physicalError]
  have hleft (a : LiftLabel (Fine D) n) :
      liftBasisDeriv a (fun q => jointDefect D α q V) q =
        liftBasisDeriv a (fun q => physicalError D α q V) q := by
    rw [hsplit]
    have h := PinSourceDivergenceProof.basisDeriv_add_germ a q (fun r => physicalError D α r V)
      (fun _ => outputDefect D α V) (fun u => g (u,ambientConfig V))
      (fun _ => outputDefect D α V)
      ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
      (differentiable_const _)
      (he.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto)
      (Filter.EventuallyEq.rfl)
    rw [h]
    have hc' : liftBasisDeriv a (fun _ : Config (Fine D) n => outputDefect D α V) q = 0 := by
      rw [Tools.liftBasisDeriv_eq_rotDeriv a (F := fun _ => outputDefect D α V)
        (differentiable_const _)]
      simp [rotDeriv]
    rw [hc', add_zero]
  have hright (a : LiftLabel (Coarse D) n) :
      liftBasisDeriv a (jointDefect D α q) V =
        liftBasisDeriv a (physicalError D α q) V + liftBasisDeriv a (outputDefect D α) V := by
    rw [hsplit]
    exact PinSourceDivergenceProof.basisDeriv_add_germ a V (physicalError D α q) (outputDefect D α)
      (fun u => g (ambientConfig q,u)) f
      ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (hf.differentiable (by simp))
      (he.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto) he'
  unfold liftAlong
  simp_rw [hleft, hright, mul_add, Finset.sum_add_distrib]
  ring

theorem cube_physical_source_bound (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (hns : (n:ℝ) ≤ Real.log D.strength)
    (e : Sph n) (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)
    (z : D.InputCoord → ℝ) (S : PinSource (Coarse D) n) (N B T : ℝ)
    (hN : 0 ≤ N) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    let V := D.chart.outputAt e w
    let q := D.chart.read V z
    (∀ a b, |D.uncut q V a b| ≤ N) →
    (∀ α, |physicalError D α q V| ≤ B) →
    (∀ α a, |liftBasisDeriv a (fun r => physicalError D α r V) q| ≤ T) →
    (∀ α a, |liftBasisDeriv a (physicalError D α q) V| ≤ T) →
    |liftDiv (fun q => D.chart.action q + D.chart.cost q V)
      (fun q => pinSource D.uncut q V S) q - PinSourceDivergenceProof.sourceOutput D V S| ≤
      2*((Fintype.card (LiftLabel (Fine D) n) : ℝ)*N+1)*T +
        2*(Fintype.card (LiftLabel (Coarse D) n) : ℝ)*B := by
  classical
  intro V q hU hval hleft hright
  have hp := cube_read_germ_pair D e hr hns w hw z
  let P := fun q V => D.chart.action q + D.chart.cost q V
  have hlinear (A' : LiftLabel (Coarse D) n → ℝ) :
      liftJointDiv P D.uncut A' q V = ∑ a, A' a * jointDefect D a q V :=
    cube_div_linear D e hn hr hc hcC hl hupper hspec q V hp A'
  have hdiff (A' : LiftLabel (Coarse D) n → ℝ) :
      liftJointDiv P D.uncut A' q V - ∑ a, A' a * outputDefect D a V =
        ∑ a, A' a * physicalError D a q V := by
    rw [hlinear, ← Finset.sum_sub_distrib]
    simp only [physicalError, mul_sub]
  have hsum (A' : LiftLabel (Coarse D) n → ℝ) (R : ℝ) (hR : 0 ≤ R)
      (hA' : ∀ a, |A' a| ≤ R) :
      |∑ a, A' a * physicalError D a q V| ≤
        (Fintype.card (LiftLabel (Coarse D) n) : ℝ)*R*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : LiftLabel (Coarse D) n, R*B := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul (hA' a) (hval a) (abs_nonneg _) hR
      _ = _ := by simp; ring
  cases S with
  | inl α =>
    let A' := pinVertical V (pinBasis α)
    have hzero := PinSourceDivergenceProof.vertical_output_zero D hn hr hl q V α
    have he : liftDiv (fun r => P r V) (fun r => D.uncut r V *ᵥ A') q =
        liftJointDiv P D.uncut A' q V := by
      unfold liftJointDiv
      rw [hzero, add_zero]
    change |liftDiv (fun r => P r V) (fun r => D.uncut r V *ᵥ A') q -
      ∑ a, A' a * outputDefect D a V| ≤ _
    rw [he, hdiff]
    exact (hsum A' 1 zero_le_one (PinSourceDivergenceProof.vertical_basis_bound V α)).trans (by
      have hcard : 0 ≤ (Fintype.card (LiftLabel (Coarse D) n) : ℝ) := by positivity
      nlinarith [mul_nonneg hcard hB,
        mul_nonneg (show 0 ≤ (Fintype.card (LiftLabel (Fine D) n) : ℝ)*N+1 by positivity) hT])
  | inr ab =>
    obtain ⟨α,β⟩ := ab
    let A' := pinBasis α
    let B' := pinBasis β
    have hb := cube_bracket_divergence D e hn hr hc hcC hl hupper hspec q V hp A' B'
    change |liftDiv (fun r => P r V) (fun r => pinBracket D.uncut A' B' r V) q -
      ((∑ a, A' a * liftBasisDeriv a (outputDefect D β) V) -
        (∑ a, B' a * liftBasisDeriv a (outputDefect D α) V) +
          ∑ a, pinComm A' B' a * outputDefect D a V)| ≤ _
    change liftDiv (fun r => P r V) (fun r => pinBracket D.uncut A' B' r V) q =
      liftAlong D.uncut A' (jointDefect D β) q V -
      liftAlong D.uncut B' (jointDefect D α) q V +
        liftJointDiv P D.uncut (pinComm A' B') q V at hb
    rw [hb, cube_along_split D hn hr hc hcC hl hupper hspec hns e w hw z β A',
      cube_along_split D hn hr hc hcC hl hupper hspec hns e w hw z α B']
    have he : liftAlong D.uncut A' (physicalError D β) q V +
          (∑ a, A' a * liftBasisDeriv a (outputDefect D β) V) -
        (liftAlong D.uncut B' (physicalError D α) q V +
          ∑ a, B' a * liftBasisDeriv a (outputDefect D α) V) +
        liftJointDiv P D.uncut (pinComm A' B') q V -
        ((∑ a, A' a * liftBasisDeriv a (outputDefect D β) V) -
          (∑ a, B' a * liftBasisDeriv a (outputDefect D α) V) +
          ∑ a, pinComm A' B' a * outputDefect D a V) =
        liftAlong D.uncut A' (physicalError D β) q V -
        liftAlong D.uncut B' (physicalError D α) q V +
          (liftJointDiv P D.uncut (pinComm A' B') q V -
            ∑ a, pinComm A' B' a * outputDefect D a V) := by ring
    rw [he, hdiff]
    have h₁ := PinSourceDivergenceProof.along_basis_bound D.uncut q V α (physicalError D β) N T
      (fun b => hU b α) (hleft β) (hright β)
    have h₂ := PinSourceDivergenceProof.along_basis_bound D.uncut q V β (physicalError D α) N T
      (fun b => hU b β) (hleft α) (hright α)
    have h₃ := hsum (pinComm A' B') 2 (by norm_num) (PinSourceDivergenceProof.comm_basis_bound α β)
    have hab : |liftAlong D.uncut A' (physicalError D β) q V -
        liftAlong D.uncut B' (physicalError D α) q V| ≤
        |liftAlong D.uncut A' (physicalError D β) q V| +
          |liftAlong D.uncut B' (physicalError D α) q V| := by
      simpa using (abs_sub_le
        (liftAlong D.uncut A' (physicalError D β) q V) 0
        (liftAlong D.uncut B' (physicalError D α) q V))
    refine (abs_add_le _ _).trans ((add_le_add (hab.trans (add_le_add h₁ h₂)) h₃).trans ?_)
    ring_nf
    exact le_rfl

end
end SigmaModel.PinTensorResidual
