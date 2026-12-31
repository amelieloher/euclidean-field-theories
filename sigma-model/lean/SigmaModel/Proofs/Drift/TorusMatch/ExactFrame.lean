module

public import SigmaModel.Proofs.Drift.TorusMatch.FrameLimit
public import SigmaModel.Proofs.Drift.TorusMatch.FoldInvariant
import SigmaModel.Proofs.Step.FormalBounds.Assembly
import SigmaModel.Proofs.Step.FormalBounds.Parts
import SigmaModel.Proofs.Tools.GramNorm.Gram
import SigmaModel.Proofs.Step.Orders.Proof
import SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Step.Symmetry.Edges
import all SigmaModel.Proofs.Spin.Output.Precision
import all SigmaModel.Proofs.Drift.TorusMatch.CutSample
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import all SigmaModel.Proofs.Drift.TorusMatch.Approximation

/-!
# Moving-frame cumulants for the full regular input, L2231–L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical LowExpansionAux Filter FormalContraction FormalBoundsEstimates
open scoped Topology Matrix

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
variable {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
variable {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ}
variable {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}

private theorem zero_ops_small (I : FormalInput X Y) (c t : ℝ) (ht : 0 ≤ t) :
    (I.ops.sub I.ops).SmallOn I.grid I.fine I.coarse c t := by
  constructor <;> constructor <;> intro x <;> simpa [StepOps.sub] using ht

private theorem exact_covariance_psd [DecidableEq X] [DecidableEq Y]
    (hO : O.IsAdapted 𝒞 g sym κ C ε ε') (T : Periods X) (U : Periods Y)
    (hTU : T.IsCoarse g U) :
    (Matrix.of (O.fold T U).cov).PosSemidef := by
  have hExact := StepSymmetry.adapted_fold_exact hO T U hTU
  let H : Matrix X X ℝ := (formalInput 0 𝒞.c₀ sym g O 0 T U).prec
  have hh : H.PosSemidef := by
    rw [show H = _ from SpinOutput.gram_decomposition (O.fold T U) T.step 𝒞.c₀]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.posSemidef_conjTranspose_mul_self _)
  have hi : H⁻¹ = (O.fold T U).cov :=
    Matrix.inv_eq_left_inv (SpinOutput.cov_gram_inverse hExact)
  rw [show Matrix.of (O.fold T U).cov = H⁻¹ from hi.symm]
  exact hh.inv

private theorem coefficient_limits
    (hO : O.IsAdapted 𝒞 g sym κ C ε ε') (hsym : sym.Nonempty)
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U)
    (n : ℕ) {h N : ℝ} (hh : 0 < h) (hN : 0 ≤ N)
    {σ : ℕ × ℕ → ℝ} (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p)
    (a : PolyCoef) (ha : InBox σ (fun _ => N) a) (y : Y) :
    let I := formalInput n 𝒞.c₀ sym g O a T U
    let J := fun i : ℕ => formalInput n 𝒞.c₀ sym g O (cutPoly a i) T U
    (∀ m, Tendsto (fun i => MvPowerSeries.coeff m ((J i).second y)) atTop
      (𝓝 (MvPowerSeries.coeff m (I.second y)))) ∧
    (∀ m, Tendsto (fun i => MvPowerSeries.coeff m ((J i).fourth y)) atTop
      (𝓝 (MvPowerSeries.coeff m (I.fourth y)))) := by
  let I := formalInput n 𝒞.c₀ sym g O a T U
  let J (i : ℕ) := formalInput n 𝒞.c₀ sym g O (cutPoly a i) T U
  obtain ⟨c,B,hc,hB⟩ := StepSymmetry.regular_small hO
  let D := max N B
  have hD : 0 ≤ D := hN.trans (le_max_left _ _)
  have hS := bound_mono_ops hB (le_max_right N B)
  have hInv := regular_foldInvariant hO.valid hO.regular T U hTU
  have hf := fold_smallOn hO.regular.grid.lawful T U hTU hInv hc.le hS
  obtain ⟨q,K,hq,hK,hbound⟩ := FormalBounds.proof n g.side 𝒞.c₀ c D
    (fun _ => h) hc (fun _ => hh)
  let E (i : ℕ) := (1+3*polyWeight h (1,0)^2)*Real.exp (-h*i)*N
  have hE (i : ℕ) : 0 ≤ E i := by dsimp [E]; positivity
  have hlim : Tendsto (fun i : ℕ => K*E i) atTop (𝓝 0) := by
    have he : Tendsto (fun i : ℕ => Real.exp (-h*i)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hh))
    simpa [E, mul_assoc] using ((he.const_mul (1+3*polyWeight h (1,0)^2)).mul_const N
      ).const_mul K
  have hb i := cutPoly_box hh.le hσ ha (i:ℝ)
  have hdiff (i : ℕ) :=
    (hbound g sym hO.regular.grid.lawful rfl hsym X Y T U hTU (O.fold T U) a hf
      (box_mono (hb i).1 (fun _ _ => le_max_left _ _))).2.2
      (O.fold T U) (cutPoly a i) (E i) (hE i) hf
      (box_mono (hb i).2.1 (fun _ _ => le_max_left _ _)) (zero_ops_small I c _ (hE i))
      (hb i).2.2 y
  refine ⟨normLe_coeff_limit hlim (fun i => ?_),normLe_coeff_limit hlim (fun i => ?_)⟩
  · exact Tools.normLe_weight_mono (hdiff i).2.2.1 (fun _ => zero_le_one)
      (anchorWeight_one_le g T U hq.le y)
  · exact Tools.normLe_weight_mono (hdiff i).2.2.2.1 (fun _ => zero_le_one)
      (anchorWeight_one_le g T U hq.le y)

/-- Exact moving-frame identities for the full regular input, using finite
template approximations at the same covariance. -/
theorem exact_frame_jets [DecidableEq X] [DecidableEq Y]
    (hO : O.IsAdapted 𝒞 g sym κ C ε ε') (hsym : sym.Nonempty)
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U)
    (n : ℕ) {h N : ℝ} (hh : 0 < h) (hN : 0 ≤ N)
    {σ : ℕ × ℕ → ℝ} (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p)
    (a : PolyCoef) (ha : InBox σ (fun _ => N) a)
    (e : Amb n) (he : ‖e‖ = 1) (v : Y → Amb n)
    (hv : ∀ y, inner ℝ e (v y) = 0) (o y : Y) :
    let I := formalInput n 𝒞.c₀ sym g O a T U
    (I.second y).eval (legValue e v 0) = (I.second y).eval (movingLegs e v 0 o 0) ∧
      2*(I.fourth y).eval (legValue e v 0) =
        iteratedDeriv 2 (fun g => (I.second y).eval (movingLegs e v 0 o g)) 0 +
          2*(I.fourth y).eval (movingLegs e v 0 o 0) := by
  let I := formalInput n 𝒞.c₀ sym g O a T U
  let J (i : ℕ) := formalInput n 𝒞.c₀ sym g O (cutPoly a i) T U
  have hJ (i : ℕ) := (cutPoly_box hh.le hσ ha (i:ℝ)).2.1
  have horder (i : ℕ) := FormalOrders.proof 𝒞 g O sym κ C ε ε' hO n (cutPoly a i)
    (fun _ => h) N (fun _ => hh) (hJ i) X Y T U hTU
  have horder' := FormalOrders.proof 𝒞 g O sym κ C ε ε' hO n a
    (fun _ => h) N (fun _ => hh) (cutPoly_box hh.le hσ ha 0).1 X Y T U hTU
  obtain ⟨hlim₂,hlim₄⟩ := coefficient_limits hO hsym T U hTU n hh hN hσ a ha y
  have hC := exact_covariance_psd hO T U hTU
  have hM (i : ℕ) := finite_field_mass (J i)
    (FormalExact.proof 𝒞 g O sym κ C ε ε' hO n (cutPoly a i) X Y T U hTU).1
  have hS (i : ℕ) := finite_origin_stencils (J i)
    (cut_origin_stencils g hO.regular.grid.lawful O n 𝒞.c₀ sym a i).templates
  have hframe (i : ℕ) := cumulant_frame_jets (J i) hC (hM i) (hS i) e he v hv o y
    (fun y j hj => (horder i y).1 j hj) (horder i y).2.1
  have hφ (a : Leg X Y) : ContDiffAt ℝ 2 (fun g => movingLegs e v 0 o g a) 0 := by
    cases a with
    | pole => exact chartSpin_smooth e (v o) 2
    | out z => exact anchorField_smooth e (v o) (v z) 2
    | noise z => exact contDiffAt_const
  exact frame_identity_limit (fun i => (horder i y).2.2.2.2.2.2.2.1)
    (fun i => (horder i y).2.2.2.2.2.2.2.2) (horder' y).2.2.2.2.2.2.2.1
    (horder' y).2.2.2.2.2.2.2.2 hlim₂ hlim₄ _ _ hφ hframe

end SigmaModel.DriftTorusMatch

