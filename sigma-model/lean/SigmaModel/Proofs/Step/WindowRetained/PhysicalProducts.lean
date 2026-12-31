module

public import SigmaModel.Proofs.Step.WindowRetained.PhysicalIntegrability

/-! Integrability of the retained product and diagonal correction,
LowWindowRetainedBound, L2012–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice)
  (Y : Lattice) (L : Finset (StepLabel Lattice Lattice))

local notation "μ" => X.noise n B ∅
local notation "E" => Periods.plane.bondsIn P

theorem origin_product_tested (h : PhysicalIntegrability X B P Y L) (hY : Y ∈ P)
    (o p : Lattice) (j k : Fin 2) :
    TestedIntegrand X B P (fun V z => originFirst X B P Y L o j V z*
      originFirst X B P Y L p k V z) := by
  have h₁ := origin_tested X B P Y L h hY o j
  have h₂ := origin_tested X B P Y L h hY p k
  apply TestedIntegrand.mul X B P h₁ h₂
  intro V hV
  have he : (fun z => originFirst X B P Y L o j V z * originFirst X B P Y L p k V z) =
      fun z => ∑ a ∈ originLabels L o j, ∑ b ∈ originLabels L p k,
        labelValue X B P Y a V z * labelValue X B P Y b V z := by
    funext z
    unfold originFirst labelValue
    rw [sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
  rw [he]
  exact integrable_finsetSum _ fun a ha => integrable_finsetSum _ fun b hb =>
    (h.product a (origin_labels_mem L o j ha) b (origin_labels_mem L p k hb)).integrable V hV

theorem repeat_tested (h : PhysicalIntegrability X B P Y L) (hY : Y ∈ P)
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P) (o : Lattice) :
    TestedIntegrand X B P (originRepeat X B P Y L o) := by
  refine ⟨fun z => origin_repeat_depends X B P Y L hY o z,?_⟩
  intro V hV
  unfold originRepeat
  apply integrable_finsetSum
  intro a ha
  have ha' := origin_labels_mem L o 0 ha
  obtain ⟨_,k,hk,R,rfl⟩ := mem_filter.mp ha
  have ho : (StepLabel.term k o R 0 : StepLabel Lattice Lattice).order = 2 := by
    simp [StepLabel.order,((ordinaryKinds_mem 0 k).mp hk).1]
  have hr : repeatedLabel (.term k o R 0) ∈ L := by
    rw [hL,repeated_label_order ho,repeated_label_supp]
    exact ⟨by decide,((hL _).mp ha').2⟩
  exact ((h.label _ hr).integrable V hV |>.const_mul 2).sub
    (by simpa only [pow_two,labelValue] using (h.product _ ha' _ ha').integrable V hV)

end SigmaModel.WindowRetained
