module

public import SigmaModel.Proofs.Exp.WeightFactor.TailReadout
public import SigmaModel.Proofs.Exp.WeightFactor.LinearJets
public import SigmaModel.Proofs.Exp.WeightFactor.ReadGeometry

/-! # Kinetic tail jet differences from finite projected bond readouts (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pairwise absolute root-row budgets before folding. -/
structure PlaneRootComparison (X Y : StepOn 𝕜 n G G') (B t : ℝ) : Prop where
  fine : ∀ e, Summable (fun f => |X.O.root e f|) ∧ Summable (fun f => |Y.O.root e f|)
    ∧ (∑' f, |X.O.root e f|) ≤ B ∧ (∑' f, |Y.O.root e f|) ≤ B
    ∧ (∑' f, |X.O.root e f-Y.O.root e f|) ≤ t
  coarse : ∀ e, Summable (fun f => |X.O.root' e f|) ∧ Summable (fun f => |Y.O.root' e f|)
    ∧ (∑' f, |X.O.root' e f|) ≤ B ∧ (∑' f, |Y.O.root' e f|) ≤ B
    ∧ (∑' f, |X.O.root' e f-Y.O.root' e f|) ≤ t

/-- The input tail does not move along a fixed-physical-spin output chart. -/
theorem tailIn_jet_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (o : G') {B t : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t) (hk : PlaneRootComparison X Y B t)
    (r : ℕ) (V : E → Config G' n) (z₀ : E) :
    LiftFlatScore.JetAt r (fun z => X.tailIn {s with V := V z} o P-Y.tailIn {s with V := V z} o P)
      z₀ ((X.edges s.B).card*(8*B*t)) := by
  have he : (fun z => X.tailIn {s with V := V z} o P-Y.tailIn {s with V := V z} o P) =
      fun _ : E => X.tailIn s o P-Y.tailIn s o P := by funext z; rfl
  rw [he]
  apply (LiftFlatScore.JetAt.const r _ z₀).mono
  rw [Real.norm_eq_abs]
  refine (tailIn_difference h s P o (B := B) (t := t) (fun e => ?_)).trans ?_
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hk.fine (X.T.lift e.1,e.2)
    exact tailIn_row_difference h s P e h₁ h₂ h₃ h₄ h₅
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ _e ∈ X.edges s.B, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        rw [abs_mul,abs_div]
        have hweight : |endWeight X.g X.T X.T' e o| ≤ 1 := by
          unfold endWeight
          split_ifs <;> norm_num
        have hmask : |X.T.mask X.S.rStar X.u s.q e| ≤ 1 := by
          unfold Periods.mask
          split <;> norm_num
        exact (mul_le_mul hweight (div_le_div_of_nonneg_right hmask (by norm_num))
          (by positivity) zero_le_one).trans (by norm_num)
      _ = _ := by simp

open Classical in
/-- A tail row on the output graph has a finite collection of common inner-product tests. -/
theorem tailOut_row_jet_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (e : EdgeOf G') {B t M : ℝ}
    (_hB : 0 ≤ B) (_ht : 0 ≤ t) (hM : 0 ≤ M) (hk : PlaneRootComparison X Y B t)
    (r : ℕ) (V : E → Config G' n) (z₀ : E)
    (hf : ∀ f : EdgeOf G', LiftFlatScore.JetAt r (fun z => X.T'.diff (V z) f) z₀ M) :
    LiftFlatScore.JetAt r
      (fun z => (∑' f, X.tailOutSummand {s with V := V z} P e f) -
        ∑' f, Y.tailOutSummand {s with V := V z} P e f) z₀
      ((X.T'.bondsIn P ×ˢ X.T'.bondsIn P).card*(2*B*t*((2:ℝ)^r*M*M))) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hk.coarse (X.T'.lift e.1,e.2)
  let S := X.T'.bondsIn P ×ˢ X.T'.bondsIn P
  have hT : Y.T' = X.T' := by rw [h.same]
  have hY : Summable (fun f => |Y.O.root' (Y.T'.lift e.1,e.2) f|) := by rw [hT]; exact h₂
  let F (j : EdgeOf G' × EdgeOf G') (z : E) :=
    inner ℝ (X.T'.diff (V z) j.1) (X.T'.diff (V z) j.2)
  have hF (j : EdgeOf G' × EdgeOf G') : LiftFlatScore.JetAt r (F j) z₀ ((2:ℝ)^r*M*M) :=
    (hf j.1).inner (hf j.2)
  have hd (j : EdgeOf G' × EdgeOf G') :
      ‖tailCoefficient X P e j-tailCoefficient Y P e j‖ ≤ 2*B*t := by
    simpa only [Real.norm_eq_abs] using tailCoefficient_difference h P e j h₁ h₂ h₃ h₄ h₅
  have H := weighted_jet_coeff_difference S (by positivity : 0 ≤ (2:ℝ)^r*M*M)
    (fun j _ => hd j) (fun j _ => hF j)
  have hEq (z : E) : (∑' f, X.tailOutSummand {s with V := V z} P e f) -
      (∑' f, Y.tailOutSummand {s with V := V z} P e f) =
      (∑ j ∈ S, tailCoefficient X P e j • F j z) -
        ∑ j ∈ S, tailCoefficient Y P e j • F j z := by
    rw [tailOut_readout X _ P e h₁,tailOut_readout Y _ P e hY]
    simp only [F,S,hT,smul_eq_mul]
  exact H.congr (Filter.Eventually.of_forall hEq)

open Classical in
/-- The finite outer sum of unmarked-output tail rows retains their jet comparison. -/
theorem tailOut_jet_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (o : G') {B t M : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t) (hM : 0 ≤ M) (hk : PlaneRootComparison X Y B t)
    (hno : ¬ hasOutput s.m) (r : ℕ) (V : E → Config G' n) (z₀ : E)
    (hf : ∀ f : EdgeOf G', LiftFlatScore.JetAt r (fun z => X.T'.diff (V z) f) z₀ M) :
    LiftFlatScore.JetAt r (fun z => X.tailOut {s with V := V z} o P-Y.tailOut {s with V := V z} o P)
      z₀ ((X.T'.bondsIn s.B).card * ((X.T'.bondsIn P ×ˢ X.T'.bondsIn P).card*
        (2*B*t*((2:ℝ)^r*M*M)))) := by
  let S := X.T'.bondsIn s.B
  let N := ((X.T'.bondsIn P ×ˢ X.T'.bondsIn P).card:ℝ)*(2*B*t*((2:ℝ)^r*M*M))
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let a (e : EdgeOf G') := coarseEndWeight X.T' e o / 2
  let F (e : EdgeOf G') (z : E) :=
    (∑' f, X.tailOutSummand {s with V := V z} P e f) -
      ∑' f, Y.tailOutSummand {s with V := V z} P e f
  have hA (e : EdgeOf G') : ‖a e‖ ≤ 1 := by
    dsimp [a]
    rw [abs_div]
    unfold coarseEndWeight
    split_ifs <;> norm_num
  have hT : Y.T' = X.T' := by rw [h.same]
  have hEq (z : E) : X.tailOut {s with V := V z} o P-Y.tailOut {s with V := V z} o P =
      ∑ e ∈ S, a e • F e z := by
    unfold StepOn.tailOut
    simp only [hT,hno,ite_false,← Finset.sum_sub_distrib,S,a,F,smul_eq_mul,mul_sub]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have H := weighted_jet S hN (fun e _ => hA e)
    (fun e _ => tailOut_row_jet_difference h s P e hB ht hM hk r V z₀ hf)
  simpa only [one_mul,N,S] using H.congr (Filter.Eventually.of_forall hEq)

end SigmaModel.WeightFactor
