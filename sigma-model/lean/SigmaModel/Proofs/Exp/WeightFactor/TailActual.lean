module

public import SigmaModel.Proofs.Exp.WeightFactor.TailJets
public import SigmaModel.Proofs.Exp.WeightFactor.ChartSetup
public import SigmaModel.Proofs.Exp.WeightFactor.JetProduct

/-! # Actual kinetic tail exponent difference, including marked values (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {𝕜 : Type} [RCLike 𝕜]

theorem tailOut_value_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (o : G') {B t : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t) (hk : PlaneRootComparison X Y B t) :
    |X.tailOut s o P-Y.tailOut s o P| ≤ (X.T'.bondsIn s.B).card*(8*B*t) := by
  refine (tailOut_difference h s P o (B := B) (t := t) (fun e => ?_)).trans ?_
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hk.coarse (X.T'.lift e.1,e.2)
    exact tailOut_row_difference h s P e h₁ h₂ h₃ h₄ h₅
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ _e ∈ X.T'.bondsIn s.B, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        rw [abs_mul,abs_div]
        have hweight : |coarseEndWeight X.T' e o| ≤ 1 := by
          unfold coarseEndWeight
          split_ifs <;> norm_num
        have hmask : |if hasOutput s.m then X.T'.mask X.S.rStar X.u' s.V e else 1| ≤ 1 := by
          split
          · unfold Periods.mask
            split <;> norm_num
          · norm_num
        exact (mul_le_mul hweight (div_le_div_of_nonneg_right hmask (by norm_num))
          (by positivity) zero_le_one).trans (by norm_num)
      _ = _ := by simp

namespace PairParameters

variable (p : PairParameters n G G')

/-- The kinetic tail is uniformly comparable along the same fixed physical-spin charts. -/
theorem tail_difference (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (hno : ¬ hasOutput p.marks ∨ (r = 0 ∧ j = 0)) (o : G') (P : Finset G') :
    ∃ L ≥ 0, ∀ (d : p.Data) (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n),
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      LiftFlatScore.JetAt r (fun z => d.X.b*
        (d.X.tailOut ⟨p.region,p.marks,rotateSpins A z V,q⟩ o P -
          d.X.tailIn ⟨p.region,p.marks,rotateSpins A z V,q⟩ o P) -
        d.Y.b*(d.Y.tailOut ⟨p.region,p.marks,rotateSpins A z V,q⟩ o P -
          d.Y.tailIn ⟨p.region,p.marks,rotateSpins A z V,q⟩ o P)) 0 (L*d.t) := by
  let B := p.Cl.B
  let M : ℝ := 2*(max 1 ((j:ℝ)*p.w))^r
  let N := ((p.ref.T'.bondsIn p.region).card:ℝ) *
    ((p.ref.T'.bondsIn P ×ˢ p.ref.T'.bondsIn P).card * (2*B*((2:ℝ)^r*M*M)) + 8*B)
  let I := ((p.ref.edges p.region).card:ℝ)*(8*B)
  let L := |2*stepH n p.L p.H p.k| * (N+I)
  have hB : 0 ≤ B := p.valid.B_pos.le
  refine ⟨L,by dsimp [L,N,I]; positivity,?_⟩
  intro d V q A hA
  let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
  have hk := regular_plane_rootComparison p.valid p.rate_nonneg d.regular d.regular' d.near
  have hw : 0 ≤ p.w := by
    unfold w
    rw [← d.regular.scaleU.2]
    exact d.positiveU.le.trans d.ratioU
  have hIn := tailIn_jet_difference d.common s P o hB d.nonneg hk r
    (fun z => rotateSpins A z V) 0
  have hI : LiftFlatScore.JetAt r (fun z => d.X.tailIn {s with V := rotateSpins A z V} o P -
      d.Y.tailIn {s with V := rotateSpins A z V} o P) 0 (I*d.t) := by
    convert hIn using 1
    simp only [s,I,d.geometry.edges]
    ring
  have hO : LiftFlatScore.JetAt r (fun z => d.X.tailOut {s with V := rotateSpins A z V} o P -
      d.Y.tailOut {s with V := rotateSpins A z V} o P) 0 (N*d.t) := by
    rcases hno with hn|⟨hr₀,hj₀⟩
    · have hf (e : EdgeOf G') : LiftFlatScore.JetAt r
          (fun z => d.X.T'.diff (rotateSpins A z V) e) 0 M := by
        unfold Periods.diff
        have H := (rotation_jet (r := r) A V (d.X.T'.tip e) hw (fun i v => hA i _ v)).sub
          (rotation_jet (r := r) A V e.1 hw (fun i v => hA i _ v))
        convert H using 1
        dsimp [M]; ring
      have H := tailOut_jet_difference d.common s P o hB d.nonneg (by dsimp [M]; positivity)
        hk hn r (fun z => rotateSpins A z V) 0 hf
      apply H.mono
      simp only [s,d.geometry.coarse,N]
      dsimp only [M]
      nlinarith [mul_nonneg (show 0 ≤ (p.ref.T'.bondsIn p.region).card * (8*B) by positivity)
        d.nonneg]
    · subst r
      subst j
      apply singleton_jet
      have H := tailOut_value_difference d.common s P o hB d.nonneg hk
      simp only [s,Real.norm_eq_abs,IntegralBase.rotate_zero] at H ⊢
      refine H.trans ?_
      rw [d.geometry.coarse]
      dsimp [N]
      have h₀ : 0 ≤ ((p.ref.T'.bondsIn P ×ˢ p.ref.T'.bondsIn P).card:ℝ)*
          (2*B*((2:ℝ)^0*M*M)) := by positivity
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (p.ref.T'.bondsIn p.region).card)
        h₀) d.nonneg]
  have H := (hO.sub hI).smul d.X.b
  have hb : d.Y.b = d.X.b := by rw [d.common.same]
  have hXb : |d.X.b| ≤ |2*stepH n p.L p.H p.k| := by
    rw [abs_of_nonneg (zero_le_one.trans d.strength)]
    exact d.regular.strength.2.trans (le_abs_self _)
  have he : (fun z => d.X.b*(d.X.tailOut {s with V := rotateSpins A z V} o P -
        d.X.tailIn {s with V := rotateSpins A z V} o P) -
      d.Y.b*(d.Y.tailOut {s with V := rotateSpins A z V} o P -
        d.Y.tailIn {s with V := rotateSpins A z V} o P)) =
      fun z => d.X.b • ((d.X.tailOut {s with V := rotateSpins A z V} o P -
        d.Y.tailOut {s with V := rotateSpins A z V} o P) -
        (d.X.tailIn {s with V := rotateSpins A z V} o P -
        d.Y.tailIn {s with V := rotateSpins A z V} o P)) := by
    funext z
    rw [hb,smul_eq_mul]
    ring
  apply (H.congr (Filter.Eventually.of_forall (congrFun he))).mono
  rw [Real.norm_eq_abs,← add_mul]
  exact (mul_le_mul_of_nonneg_right hXb (by
    have ht := d.nonneg
    dsimp [N,I]; positivity)).trans_eq (by dsimp [L]; ring)

end PairParameters
end SigmaModel.WeightFactor

