module

public import SigmaModel.Proofs.Step.WindowRetained.OriginCumulants
public import SigmaModel.Proofs.Step.WindowRetained.TestedIntegrands
public import SigmaModel.Proofs.Step.WindowRetained.PlaneLaws
public import SigmaModel.Proofs.Step.WindowRetained.ExtensionJets

/-! Measurability, integrability and separation of all retained physical factors,
LowWindowRetainedBound, L2012–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice)
  (Y : Lattice) (L : Finset (StepLabel Lattice Lattice))

local notation "μ" => X.noise n B ∅
local notation "E" => Periods.plane.bondsIn P

@[expose] noncomputable def labelValue (a : StepLabel Lattice Lattice)
    (V : Config Lattice n) (z : X.free B ∅ × Fin n → ℝ) : ℝ :=
  X.factor (X.calmState B (constantExtension P Y V) z) a

structure PhysicalIntegrability : Prop where
  label : ∀ a ∈ L, TestedIntegrand X B P (labelValue X B P Y a)
  product : ∀ a ∈ L, ∀ b ∈ L, TestedIntegrand X B P
    (fun V z => labelValue X B P Y a V z*labelValue X B P Y b V z)
  separation : ∀ a ∈ L, a.order = 2 → ∀ b ∈ L, b.order = 2 → Disjoint (X.supp a) (X.supp b) →
    ∀ V, (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X.u') →
      integralCovariance μ (labelValue X B P Y a V) (labelValue X B P Y b V) = 0

theorem label_value_depends (hY : Y ∈ P) (a : StepLabel Lattice Lattice)
    (z : X.free B ∅ × Fin n → ℝ) :
    DependsOn (labelValue X B P Y a · z) (P : Set Lattice) := by
  intro V W h
  simp only [labelValue]
  rw [constantExtension_depends P Y hY V W h]

theorem physical_integrability (hP : P ⊆ B) (hY : Y ∈ P) (hT : X.T' = Periods.plane)
    (hL : ∀ a ∈ L, a.order < 6 ∧ X.supp a ⊆ P)
    (hLaw : PlaneLaws X) (hPSD : (X.matC B ∅).PosSemidef)
    (hScales : ExpRegion.ReadScales X.toStepData) (hc : X.T.IsCoarse X.g X.T')
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ) : PhysicalIntegrability X B P Y L := by
  have H (V : Config Lattice n) (hV : ∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X.u') :=
    common_retained_factors X B (constantExtension P Y V) hP
      (by rw [hT]; exact extension_chords Periods.plane P Y X.u' V hV)
      (hLaw.integrand B (constantExtension P Y V)) hPSD hScales hc hF hK L hL
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact ⟨label_value_depends X B P Y hY a,fun V hV => (H V hV).1 a ha⟩
  · intro a ha b hb
    exact ⟨fun z V W h => congrArg₂ (· * ·) (label_value_depends X B P Y hY a z h)
      (label_value_depends X B P Y hY b z h),fun V hV => (H V hV).2.1 a ha b hb⟩
  · intro a ha hoa b hb hob hd V hV
    have hh := (H V hV).2.2 a ha hoa b hb hob hd
    unfold integralCovariance labelValue
    exact sub_eq_zero.mpr hh

theorem origin_tested (h : PhysicalIntegrability X B P Y L) (hY : Y ∈ P)
    (o : Lattice) (j : Fin 2) : TestedIntegrand X B P (originFirst X B P Y L o j) := by
  refine ⟨fun z => origin_first_depends X B P Y L hY o j z,?_⟩
  intro V hV
  unfold originFirst
  exact integrable_finsetSum _ fun a ha => (h.label a (origin_labels_mem L o j ha)).integrable V hV

theorem origin_sum_tested (h : PhysicalIntegrability X B P Y L) (hY : Y ∈ P)
    (o : Lattice) :
    TestedIntegrand X B P (fun V z => originFirst X B P Y L o 0 V z+
      originFirst X B P Y L o 1 V z) := by
  have h₀ := origin_tested X B P Y L h hY o 0
  have h₁ := origin_tested X B P Y L h hY o 1
  exact ⟨fun z V W he => congrArg₂ (· + ·) (h₀.locality z he) (h₁.locality z he),
    fun V hV => (h₀.integrable V hV).add (h₁.integrable V hV)⟩

end SigmaModel.WindowRetained
