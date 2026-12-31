module

public import SigmaModel.Proofs.Step.WindowRetained.CumulantIntegral
public import SigmaModel.Proofs.Step.WindowRetained.PairLabels
public import SigmaModel.Proofs.Step.WindowRetained.PairAnchor
public import SigmaModel.Proofs.Step.WindowRetained.PairDiagonal

/-! The ordered cumulant sum and the repetition correction, LowWindowRetainedBound, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (B : Finset G') (V : Config G' n)

@[expose] noncomputable def factorMean (a : StepLabel G G') : 𝕜 :=
  ∫ z, X.factor (X.calmState B V z) a ∂X.noise n B ∅

@[expose] noncomputable def factorJoint (a b : StepLabel G G') : 𝕜 :=
  ∫ z, X.factor (X.calmState B V z) a * X.factor (X.calmState B V z) b ∂X.noise n B ∅

@[expose] noncomputable def connectedJoint (a b : StepLabel G G') : 𝕜 :=
  if Disjoint (X.supp a) (X.supp b) then factorMean X B V a * factorMean X B V b
  else factorJoint X B V a b

theorem factorJoint_comm (a b : StepLabel G G') :
    factorJoint X B V a b = factorJoint X B V b a := by
  unfold factorJoint
  congr 1
  funext z
  exact mul_comm _ _

theorem connectedJoint_comm (a b : StepLabel G G') :
    connectedJoint X B V a b = connectedJoint X B V b a := by
  by_cases hd : Disjoint (X.supp a) (X.supp b)
  · simp [connectedJoint, hd, hd.symm, mul_comm]
  · have hn : ¬ Disjoint (X.supp b) (X.supp a) := fun h => hd h.symm
    simp [connectedJoint, hd, hn, factorJoint_comm]

/-- A retained label's support is nonempty, since it contains the exponent origin. -/
theorem order_two_support_nonempty (a : StepLabel G G') (ha : a.order = 2) :
    (X.supp a).Nonempty := by
  obtain ⟨k,o,R,rfl,_⟩ := order_two_label a ha
  refine ⟨o, ?_⟩
  unfold StepOn.supp wide
  refine mem_biUnion.mpr ⟨o, by simp [StepOn.place], mem_image.mpr
    ⟨X.T'.lift o, ?_, X.T'.proj_lift o⟩⟩
  unfold planeBall
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    simp
  · intro i
    simp
  · rw [sub_self]
    simp [euclNorm]
    positivity

variable {X B V} {P : Finset G'} (h : CommonRegion X P B V)

include h in
/-- The mean of one ordinary retained label, including a retained second power. -/
theorem single_value_mean (Y : G') (a : StepLabel G G') (ha : a.order < 6)
    (hs : X.supp a ⊆ P) :
    singleValue X.selections Y V a = (X.anchor a Y : 𝕜) * factorMean X B V a := by
  cases a with
  | term k o R r =>
    rw [singleValue, ite_eq_left (base_term_single X k o R r), h.single k o R r hs]
    rfl
  | _ => simp [StepLabel.order] at ha

include h in
/-- In the pair sum both the omitted diagonal and disjoint supports can be encoded by
one symmetric joint-moment function. -/
theorem pair_value_connected (Y : G') (a b : StepLabel G G')
    (ha : a.order = 2) (hb : b.order = 2) (hsa : X.supp a ⊆ P) (hsb : X.supp b ⊆ P) :
    pairValue X.selections Y V (a,b) =
      (((X.anchor a Y + X.anchor b Y) / 2 : ℝ) : 𝕜) *
        ((if a ≠ b then connectedJoint X B V a b else 0) -
          factorMean X B V a * factorMean X B V b) := by
  rw [h.pair_value Y a b ha hb hsa hsb]
  by_cases hd : Disjoint (X.supp a) (X.supp b)
  · have hne : a ≠ b := by
      intro he
      subst b
      exact (order_two_support_nonempty X a ha).ne_empty (disjoint_self.mp hd)
    simp [connectedJoint, hd, hne]
  · simp only [hd, not_false_eq_true, ite_true, connectedJoint, ite_false, factorMean, factorJoint]

end SigmaModel.WindowRetained
