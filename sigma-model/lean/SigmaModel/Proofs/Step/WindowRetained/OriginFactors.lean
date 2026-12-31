module

public import SigmaModel.Proofs.Step.WindowRetained.OriginChargeBound
public import SigmaModel.Proofs.Step.WindowRetained.CalmGrouping
public import SigmaModel.Proofs.Step.WindowRetained.OutputRead

/-! Retained first powers and diagonal correction with the common output read set,
LowWindowRetainedBound, L2012–L2038. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice)
  (Y : Lattice) (L : Finset (StepLabel Lattice Lattice))

@[expose] noncomputable def originLabels (o : Lattice) (j : Fin 2) :
    Finset (StepLabel Lattice Lattice) :=
  L.filter fun a => ∃ k ∈ ordinaryKinds j, ∃ R, a = .term k o R 0

@[expose] noncomputable def originFirst (o : Lattice) (j : Fin 2)
    (V : Config Lattice n) (Z : X.free B ∅ × Fin n → ℝ) : ℝ :=
  ∑ a ∈ originLabels L o j, X.factor (X.calmState B (constantExtension P Y V) Z) a

@[expose] noncomputable def originRepeat (o : Lattice)
    (V : Config Lattice n) (Z : X.free B ∅ × Fin n → ℝ) : ℝ :=
  ∑ a ∈ originLabels L o 0,
    (2*X.factor (X.calmState B (constantExtension P Y V) Z) (repeatedLabel a) -
      X.factor (X.calmState B (constantExtension P Y V) Z) a^2)

theorem origin_first_depends (hY : Y ∈ P) (o : Lattice) (j : Fin 2)
    (Z : X.free B ∅ × Fin n → ℝ) :
    DependsOn (originFirst X B P Y L o j · Z) (P : Set Lattice) := by
  intro V W h
  simp only [originFirst]
  rw [constantExtension_depends P Y hY V W h]

theorem origin_repeat_depends (hY : Y ∈ P) (o : Lattice)
    (Z : X.free B ∅ × Fin n → ℝ) :
    DependsOn (originRepeat X B P Y L o · Z) (P : Set Lattice) := by
  intro V W h
  simp only [originRepeat]
  rw [constantExtension_depends P Y hY V W h]

theorem origin_repeat_eq (o : Lattice) (V : Config Lattice n)
    (Z : X.free B ∅ × Fin n → ℝ) :
    originRepeat X B P Y L o V Z = repetitionCorrection X
      (L.filter (fun a => a.order = 2)) o (X.calmState B (constantExtension P Y V) Z) := by
  unfold originRepeat originLabels repetitionCorrection
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a.order = 2
  · obtain ⟨k,u,R,rfl,hk⟩ := order_two_label a ha
    have hks : k ≠ .smooth := by intro h; subst k; simp [TermKind.order] at hk
    have hm : k ∈ ordinaryKinds 0 := (ordinaryKinds_mem 0 k).mpr (by simpa using ⟨hk,hks⟩)
    by_cases hu : u = o
    · subst u
      simp [ha,hm,StepOn.anchor]
    · simp [ha,StepOn.anchor,hu]
  · have hn : ¬ ∃ k ∈ ordinaryKinds 0, ∃ R, a = .term k o R 0 := by
      rintro ⟨k,hk,R,rfl⟩
      have h := (ordinaryKinds_mem 0 k).mp hk
      exact ha (by simp [StepLabel.order,h.1])
    simp [ha,hn]

end SigmaModel.WindowRetained
