module

public import SigmaModel.Proofs.Pin.Inputs.VerticalField
public import SigmaModel.Proofs.Pin.Inputs.CutoffMoment
public import SigmaModel.Proofs.Pin.Inputs.Horizontal
public import SigmaModel.Proofs.Pin.Transport.Error

/-! The discarded vertical field of L4621, contracted by Hölder on the bad patch. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory Bg PinLocalResidual PinVerticalProof
open scoped ENNReal Matrix

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)}
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
local notation "law" => R.law X J

theorem vertical_pointwise (H : SmoothData (X := X) R k)
    (i : Fin J) (hi : i.val < k.val) (q : X.LocHistory J n) (x : X.Grp i)
    (M B : ℝ) (hM : 1 ≤ M)
    (h : StepControl (R.lift i) X i R.order R.grid R.strength R.beta M B)
    (hc : (X.per i).IsCoarse (R.lift i).grid (X.per (i.val+1)))
    (hs : 2 ≤ Real.log (R.lift i).strength) :
    let P := R.atLevel X k A (i.val+1) q
    let C := (Fintype.card (RotPlane n):ℝ) *
        ((Fintype.card (RotPlane n):ℝ)*(1+2*n) +
          4*(Fintype.card (RotPlane n):ℝ) + 4*(Fintype.card (RotPlane n):ℝ)^2+4)*M^3
    ‖liftAtSite (pinVertical (q i.castSucc) (R.stepError X k A i q)) x‖ ≤
      cutoffGap R i x q *
        ((∑ S ∈ sourceSupport (R.lift i) X i x, C*|sourceWeight P.1 P.2 S|) +
          ∑ Y, |prediction i R X x Y| * ∑ a : RotPlane n, |P.1 (Y,a)|) := by
  intro P C
  let D := R.lift i
  let v := q i.castSucc
  let V := q i.succ
  let F := D.pinFieldSource X i v V P -
    pinDiv (X.pinConditionalAction R.grid R.strength R.beta i V)
      (fun r => D.pinLocal R.order X i r V P.1 P.2) v
  let T := D.pinTransport R.transport X i v V P.1
  have he : liftAtSite (pinVertical v (R.stepError X k A i q)) x =
      cutoffGap R i x q • liftAtSite (pinVertical v (F-T)) x := by
    apply PiLp.ext
    intro τ
    exact (PinTransportSplit.proof X R k A i hi q x).1 τ
  rw [he,norm_smul,Real.norm_of_nonneg (cutoffGap_range i x q).1]
  apply mul_le_mul_of_nonneg_left _ (cutoffGap_range i x q).1
  rw [projectPlane_site]
  refine (projectPlane_contract _ _).trans ?_
  rw [← siteRead_eq x,map_sub,siteRead_eq,siteRead_eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact field_bound A i q x M B hM h hc hs
  · exact transport_bound i q x P.1 H.transport (H.strength i hi)

private theorem gap_weight {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p E V W : ℝ} (hp : 1 ≤ p) (hE : 0 ≤ E) (_hV : 0 ≤ V) (hW : 0 ≤ W)
    (g w : Ω → ℝ) (hg : MemLp g (ENNReal.ofReal (2*p)) μ)
    (hw : MemLp w (ENNReal.ofReal (2*p)) μ)
    (hg' : eLpNorm g (ENNReal.ofReal (2*p)) μ ≤ ENNReal.ofReal E)
    (hw' : eLpNorm w (ENNReal.ofReal (2*p)) μ ≤ ENNReal.ofReal V) :
    eLpNorm (fun q => W*(g q*|w q|)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (W*(E*V)) := by
  change eLpNorm (W • fun q => g q*|w q|) (ENNReal.ofReal p) μ ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,abs_of_nonneg hW,ENNReal.ofReal_mul hW]
  apply mul_le_mul' le_rfl
  refine (holder_two (by linarith : 0 < p) hg hw.norm).trans ?_
  rw [eLpNorm_norm (f := w) hw.aestronglyMeasurable,ENNReal.ofReal_mul hE]
  exact mul_le_mul' hg' hw'

theorem vertical_mem (H : SmoothData (X := X) R k)
    (hA : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a))
    (i : Fin J) (hi : i.val < k.val) (p : ℝ) (x : X.Grp i) [IsFiniteMeasure law] :
    MemLp (fun q => liftAtSite (pinVertical (q i.castSucc) (R.stepError X k A i q)) x)
      (ENNReal.ofReal p) law := by
  apply memLp_piLp_iff.mpr
  intro τ
  exact (vertical_smooth (fun q => R.stepError X k A i (X.pinHistory q))
    (stepError_smooth A H hA i hi) (fun y => ⟨i.castSucc,y⟩) (x,τ)).history_memLp law _

theorem vertical_error_bound (H : SmoothData (X := X) R k)
    {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (i : Fin J) (hi : i.val < k.val) (p E V M B : ℝ)
    (hp : 1 ≤ p) (hE : 0 ≤ E) (hV : 0 ≤ V) (hM : 1 ≤ M)
    [IsFiniteMeasure law] (x : X.Grp i)
    (h : StepControl (R.lift i) X i R.order R.grid R.strength R.beta M B)
    (hc : (X.per i).IsCoarse (R.lift i).grid (X.per (i.val+1)))
    (hs : 2 ≤ Real.log (R.lift i).strength)
    (hgap : eLpNorm (cutoffGap R i x) (ENNReal.ofReal (2*p)) law ≤ ENNReal.ofReal E)
    (hw : pinSup law (2*p) (fun S q => sourceWeight (R.atLevel X k A (i.val+1) q).1
      (R.atLevel X k A (i.val+1) q).2 S) ≤ ENNReal.ofReal V) :
    let C := (Fintype.card (RotPlane n):ℝ) *
        ((Fintype.card (RotPlane n):ℝ)*(1+2*n) +
          4*(Fintype.card (RotPlane n):ℝ) + 4*(Fintype.card (RotPlane n):ℝ)^2+4)*M^3
    eLpNorm (fun q => liftAtSite (pinVertical (q i.castSucc) (R.stepError X k A i q)) x)
      (ENNReal.ofReal p) law ≤ ENNReal.ofReal
        ((C*(sourceSupport (R.lift i) X i x).card +
          (∑ Y, |prediction i R X x Y|)*Fintype.card (RotPlane n))*(E*V)) := by
  classical
  intro C
  let F := sourceSupport (R.lift i) X i x
  let G := fun q => cutoffGap R i x q
  let w := fun S q => sourceWeight (R.atLevel X k A (i.val+1) q).1
    (R.atLevel X k A (i.val+1) q).2 S
  let u := fun S q => C*(G q*|w S q|)
  let v := fun (a : LiftLabel (X.Grp (i.val+1)) n) q =>
    |prediction i R X x a.1| *(G q*|w (.inl a) q|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm := (cutoffGap_smooth (R := R) i x).history_memLp law (ENNReal.ofReal (2*p))
  have hnorm (S : PinSource (X.Grp (i.val+1)) n) :
      eLpNorm (w S) (ENNReal.ofReal (2*p)) law ≤ ENNReal.ofReal V :=
    (le_pinSup law (2*p) w S).trans hw
  have hmem (S : PinSource (X.Grp (i.val+1)) n) :
      MemLp (w S) (ENNReal.ofReal (2*p)) law :=
    (weight_smooth A H hA.2.1 i S).history_memLp law _
  have hu S : eLpNorm (u S) (ENNReal.ofReal p) law ≤ ENNReal.ofReal (C*(E*V)) :=
    gap_weight hp hE hV hC G (w S) hm (hmem S) hgap (hnorm S)
  have hv a : eLpNorm (v a) (ENNReal.ofReal p) law ≤
      ENNReal.ofReal (|prediction i R X x a.1| *(E*V)) :=
    gap_weight hp hE hV (abs_nonneg _) G (w (.inl a)) hm (hmem _) hgap (hnorm _)
  have hdom (q : X.LocHistory J n) :
      ‖liftAtSite (pinVertical (q i.castSucc) (R.stepError X k A i q)) x‖ ≤
        ‖(∑ S ∈ F, u S q) + ∑ a, v a q‖ := by
    rw [Real.norm_of_nonneg (add_nonneg
      (Finset.sum_nonneg fun S _ => mul_nonneg hC (mul_nonneg (cutoffGap_range i x q).1
        (abs_nonneg _)))
      (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (mul_nonneg
        (cutoffGap_range i x q).1 (abs_nonneg _))))]
    refine (vertical_pointwise A H i hi q x M B hM h hc hs).trans_eq ?_
    dsimp only [G,u,v,w,F]
    rw [mul_add,Finset.mul_sum,Fintype.sum_prod_type,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro S _
      ring
    · apply Finset.sum_congr rfl
      intro Y _
      simp only [Finset.mul_sum,sourceWeight]
      apply Finset.sum_congr rfl
      intro τ _
      ring
  refine (eLpNorm_mono (vertical_mem A H hA.2.1 i hi p x).aestronglyMeasurable hdom).trans ?_
  calc
    _ ≤ eLpNorm (fun q => ∑ S ∈ F, u S q) (ENNReal.ofReal p) law +
        eLpNorm (fun q => ∑ a, v a q) (ENNReal.ofReal p) law :=
      eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)
    _ ≤ (∑ S ∈ F, eLpNorm (u S) (ENNReal.ofReal p) law) +
        ∑ a, eLpNorm (v a) (ENNReal.ofReal p) law :=
      add_le_add (sum_moment_le F u hp) (sum_moment_le Finset.univ v hp)
    _ ≤ (∑ S ∈ F, ENNReal.ofReal (C*(E*V))) +
        ∑ a : LiftLabel (X.Grp (i.val+1)) n, ENNReal.ofReal
          (|prediction i R X x a.1| *(E*V)) :=
      add_le_add (Finset.sum_le_sum fun S _ => hu S) (Finset.sum_le_sum fun a _ => hv a)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [Finset.sum_const,nsmul_eq_mul,Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [F]
      ring

end SigmaModel.PinInputs

