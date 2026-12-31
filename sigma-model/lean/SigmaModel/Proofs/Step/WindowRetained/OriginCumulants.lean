module

public import SigmaModel.Proofs.Step.WindowRetained.OriginFactors
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceLinear

/-! Exact expression of the retained physical cumulants as sums over their origins,
LowWindowRetainedBound, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B : Finset Lattice)
  (Y : Lattice) (L : Finset (StepLabel Lattice Lattice))

local notation "P" => X.T'.ball X.M' Y
local notation "E" => X.T'.bondsIn P
local notation "μ" => X.noise n B ∅

theorem origin_labels_mem (o : Lattice) (j : Fin 2) {a : StepLabel Lattice Lattice}
    (ha : a ∈ originLabels L o j) : a ∈ L := (mem_filter.mp ha).1

theorem origin_integrable (V : Config Lattice n)
    (hi : ∀ a ∈ L, Integrable (fun z => X.factor (X.calmState B (constantExtension P Y V) z) a) μ)
    (o : Lattice) (j : Fin 2) : Integrable (originFirst X B P Y L o j V) μ := by
  unfold originFirst
  exact integrable_finsetSum _ fun a ha => hi a (origin_labels_mem L o j ha)

theorem origin_product_integrable (V : Config Lattice n)
    (hip : ∀ a ∈ L, ∀ b ∈ L, Integrable (fun z =>
      X.factor (X.calmState B (constantExtension P Y V) z) a *
      X.factor (X.calmState B (constantExtension P Y V) z) b) μ)
    (o p : Lattice) (j k : Fin 2) :
    Integrable (fun z => originFirst X B P Y L o j V z *
      originFirst X B P Y L p k V z) μ := by
  have he : (fun z => originFirst X B P Y L o j V z * originFirst X B P Y L p k V z) =
      fun z => ∑ a ∈ originLabels L o j, ∑ b ∈ originLabels L p k,
        X.factor (X.calmState B (constantExtension P Y V) z) a *
          X.factor (X.calmState B (constantExtension P Y V) z) b := by
    funext z
    unfold originFirst
    rw [sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
  rw [he]
  exact integrable_finsetSum _ fun a ha => integrable_finsetSum _ fun b hb =>
    hip a (origin_labels_mem L o j ha) b (origin_labels_mem L p k hb)

theorem origin_covariance_sum (V : Config Lattice n) (o p : Lattice) (j k : Fin 2)
    (hi : ∀ a ∈ L, Integrable (fun z => X.factor (X.calmState B (constantExtension P Y V) z) a) μ)
    (hip : ∀ a ∈ L, ∀ b ∈ L, Integrable (fun z =>
      X.factor (X.calmState B (constantExtension P Y V) z) a *
      X.factor (X.calmState B (constantExtension P Y V) z) b) μ) :
    integralCovariance μ (originFirst X B P Y L o j V) (originFirst X B P Y L p k V) =
      ∑ a ∈ originLabels L o j, ∑ b ∈ originLabels L p k,
        integralCovariance μ
          (fun z => X.factor (X.calmState B (constantExtension P Y V) z) a)
          (fun z => X.factor (X.calmState B (constantExtension P Y V) z) b) := by
  unfold originFirst
  exact covariance_sum_both μ _ _ _ _
    (fun a ha => hi a (origin_labels_mem L o j ha))
    (fun b hb => hi b (origin_labels_mem L p k hb))
    (fun a ha b hb => hip a (origin_labels_mem L o j ha) b (origin_labels_mem L p k hb))

theorem physical_origin_cumulants (V : Config Lattice n)
    (h : CommonRegion X P B (constantExtension P Y V))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P)
    (hi : ∀ a ∈ L, Integrable (fun z => X.factor (X.calmState B (constantExtension P Y V) z) a) μ)
    (hip : ∀ a ∈ L, ∀ b ∈ L, Integrable (fun z =>
      X.factor (X.calmState B (constantExtension P Y V) z) a *
      X.factor (X.calmState B (constantExtension P Y V) z) b) μ)
    (hsep : ∀ a ∈ L, a.order = 2 → ∀ b ∈ L, b.order = 2 → Disjoint (X.supp a) (X.supp b) →
      factorJoint X B (constantExtension P Y V) a b =
        factorMean X B (constantExtension P Y V) a * factorMean X B (constantExtension P Y V) b) :
    -((X.lowOut-X.smoothSingles).gather X.T' X.M' Y P E (constantExtension P Y V)) =
      (∫ z, originFirst X B P Y L Y 0 V z+originFirst X B P Y L Y 1 V z ∂μ) +
      (2:ℝ)⁻¹ * (∑ o ∈ P, integralCovariance μ
        (originFirst X B P Y L Y 0 V) (originFirst X B P Y L o 0 V)) +
      (2:ℝ)⁻¹ * ∫ z, originRepeat X B P Y L Y V z ∂μ := by
  let A := L.filter (fun a => a.order = 2)
  let F := L.filter IsOrdinaryFirst
  have h₁ (z : X.free B ∅ × Fin n → ℝ) : anchoredFactor X F Y
      (X.calmState B (constantExtension P Y V) z) =
      originFirst X B P Y L Y 0 V z + originFirst X B P Y L Y 1 V z :=
    anchored_first_sum X L _ Y (fun a ha => ((hL a).mp ha).1)
  have h₂ (o : Lattice) (z : X.free B ∅ × Fin n → ℝ) : anchoredFactor X A o
      (X.calmState B (constantExtension P Y V) z) =
      originFirst X B P Y L o 0 V z := anchored_two_sum X L _ o
  have hfirst (a : StepLabel Lattice Lattice) (ha : a.order = 2) : IsOrdinaryFirst a := by
    obtain ⟨k,o,R,rfl,hk⟩ := order_two_label a ha
    exact ⟨k,o,R,rfl,by intro he; subst k; simp [TermKind.order] at hk⟩
  have h₃ (z : X.free B ∅ × Fin n → ℝ) : totalFactor X A
      (X.calmState B (constantExtension P Y V) z) =
      ∑ o ∈ P, originFirst X B P Y L o 0 V z := by
    rw [totalFactor_eq_anchor_sum X P A (fun a ha =>
      ⟨hfirst a (mem_filter.mp ha).2,((hL a).mp (mem_filter.mp ha).1).2⟩)]
    exact sum_congr rfl (fun o _ => h₂ o z)
  have H := gathered_integral X Y B (constantExtension P Y V) h L hL hi
    (fun a ha _ b hb _ => hip a ha b hb) hsep
  dsimp only at H
  have eF : (fun z => anchoredFactor X (L.filter IsOrdinaryFirst) Y
      (X.calmState B (constantExtension P Y V) z)) =
      fun z => originFirst X B P Y L Y 0 V z+originFirst X B P Y L Y 1 V z := funext h₁
  have eA : (fun z => anchoredFactor X (L.filter (fun a => a.order = 2)) Y
      (X.calmState B (constantExtension P Y V) z)) =
      originFirst X B P Y L Y 0 V := funext (h₂ Y)
  have eT : (fun z => totalFactor X (L.filter (fun a => a.order = 2))
      (X.calmState B (constantExtension P Y V) z)) =
      fun z => ∑ o ∈ P, originFirst X B P Y L o 0 V z := funext h₃
  have eR : (fun z => repetitionCorrection X (L.filter (fun a => a.order = 2)) Y
      (X.calmState B (constantExtension P Y V) z)) =
      originRepeat X B P Y L Y V := funext fun z => (origin_repeat_eq X B P Y L Y V z).symm
  rw [eF,eA,eT,eR] at H
  rw [H]
  rw [covariance_sum_right μ P _ _ (fun o _ => origin_integrable X B Y L V hi o 0)
    (fun o _ => origin_product_integrable X B Y L V hip Y o 0 0)]

end SigmaModel.WindowRetained
