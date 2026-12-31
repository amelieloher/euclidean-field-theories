module

public import SigmaModel.Proofs.Step.WindowRetained.CalmCommonApprox
public import SigmaModel.Proofs.Step.WindowRetained.WindowSetup
public import SigmaModel.Proofs.Step.WindowRetained.OriginCalmJets
public import SigmaModel.Proofs.Step.WindowRetained.CalmFormalJets
public import SigmaModel.Proofs.Step.WindowRetained.WindowBuffer
public import SigmaModel.Proofs.Step.WindowRetained.InteriorGeometry
public import SigmaModel.Proofs.Step.WindowRetained.IntegratedPairTruncation

/-! Common calm-event bounds at every inner origin, LowWindowRetainedBound,
L2026–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical CommonRead LowExpansionAux FormalBoundsEstimates

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)
  (L : Finset (StepLabel Lattice Lattice))

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "W" => lowMomentWindow X₀ Y
local notation "B" => paddedRegion X Y
local notation "E" => Periods.plane.bondsIn P
local notation "J" => StepOn.windowLegs X W
local notation "Ω" => (StepOn.free X B ∅ × Fin n → ℝ)

structure CalmRegionalBounds (K R : ℝ) : Prop where
  single : ∀ o, Periods.plane.dist Y o ≤ (X₀.M':ℝ)/2 → ∀ Z ∈ (X).calm B K,
    Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      originFirst X B P Y L o 0 V Z+originFirst X B P Y L o 1 V Z-
        windowFormalValue Y B Z o J 6 V) (R*X₀.eps^6)
  leading : ∀ o, Periods.plane.dist Y o ≤ (X₀.M':ℝ)/2 → ∀ Z ∈ (X).calm B K,
    Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      originFirst X B P Y L o 0 V Z-windowFormalValue Y B Z o J 4 V) (R*X₀.eps^4)
  physical : ∀ o, Periods.plane.dist Y o ≤ (X₀.M':ℝ)/2 → ∀ Z ∈ (X).calm B K,
    Periods.plane.SmoothLe 8 X₀.u' Y E (originFirst X B P Y L o 0 · Z) (R*X₀.eps^2)
  formal : ∀ o, Periods.plane.dist Y o ≤ (X₀.M':ℝ)/2 → ∀ Z ∈ (X).calm B K,
    Periods.plane.SmoothLe 8 X₀.u' Y E (windowFormalValue Y B Z o J 4) (R*X₀.eps^2)
  repeated : ∀ Z ∈ (X).calm B K,
    Periods.plane.SmoothLe 8 X₀.u' Y E (originRepeat X B P Y L Y · Z) 0
  coefficient : ∀ o j, j ≤ 5 → ∀ Z ∈ (X).calm B K,
    Periods.plane.SmoothLe 8 X₀.u' Y E (weightedCoefficient X₀ Y B W o j · Z)
      (R*X₀.eps^(retainedCouplingOrder j))

theorem regional_calm_transfer {K R J₀ : ℝ} {s : ℕ} (_hK : 1 ≤ K)
    (_hR : 0 ≤ R) (hJ : 100 ≤ J₀) (hX : X₀.IsLarge s J₀)
    (hb : RetainedBasic n X₀ K) (hG : PlaneGaussianInputs n X₀ K)
    (hm : PlaneCalmMargins n X₀ K)
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ (X).supp a ⊆ P)
    (hnear : ∀ o, wide X₀.g Periods.plane X₀.M 21 {o} ⊆ P →
      ∀ Z ∈ (X).calm B K, (∀ a ∉ J, (X₀.M':ℝ)/2 ≤ legDistance (X₀.shortIn n) o a) →
      Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
        commonFactor Y B Z o 0 V+commonFactor Y B Z o 1 V-windowFormalValue Y B Z o J 6 V)
        (R*X₀.eps^6) ∧
      Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
        commonFactor Y B Z o 0 V-windowFormalValue Y B Z o J 4 V) (R*X₀.eps^4) ∧
      Periods.plane.SmoothLe 8 X₀.u' Y E (commonFactor Y B Z o 0) (R*X₀.eps^2) ∧
      Periods.plane.SmoothLe 8 X₀.u' Y E (windowFormalValue Y B Z o J 4) (R*X₀.eps^2))
    (hcoef : ∀ o j, j ≤ 5 → ∀ Z ∈ (X).calm B K,
      Periods.plane.SmoothLe 8 X₀.u' Y E (weightedCoefficient X₀ Y B W o j · Z)
        (R*X₀.eps^(retainedCouplingOrder j))) :
    CalmRegionalBounds (n := n) X₀ Y L K R := by
  have hM : 0 < X₀.M := by
    exact_mod_cast (show (0:ℝ) < X₀.M by linarith [hX.range.1])
  have hu := hX.ratioU.1.trans_le hX.ratioU.2.1
  have hKu := mul_pos (zero_lt_one.trans_le hb.chart) hX.ratioU.1
  have margins (Z : Ω) (hZ : Z ∈ (X).calm B K) (V : Config Lattice n)
      (hV : ∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X₀.u') :
      CalmReadMargins X ((X).calmState B (constantExtension P Y V) Z) P :=
    hm hM (by linarith [hX.one_le_p]) B P _ Z (gather_subset_padding X₀ Y)
      (extension_good X₀ Y V hV) hZ
  have near (o : Lattice) (ho : Periods.plane.dist Y o ≤ (X₀.M':ℝ)/2)
      (Z : Ω) (hZ : Z ∈ (X).calm B K) :
      (Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
        originFirst X B P Y L o 0 V Z+originFirst X B P Y L o 1 V Z-
          windowFormalValue Y B Z o J 6 V) (R*X₀.eps^6) ∧
      Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
        originFirst X B P Y L o 0 V Z-windowFormalValue Y B Z o J 4 V) (R*X₀.eps^4) ∧
      Periods.plane.SmoothLe 8 X₀.u' Y E (originFirst X B P Y L o 0 · Z) (R*X₀.eps^2)) ∧
      Periods.plane.SmoothLe 8 X₀.u' Y E (windowFormalValue Y B Z o J 4) (R*X₀.eps^2) := by
    have hshort := interior_short_support X rfl hG.read.grid
      (by exact_mod_cast hb.side) (hJ.trans hX.range.2) hX.ratioM.2 ho
    have h21 : wide X₀.g Periods.plane X₀.M 21 {o} ⊆ P :=
      (IntegralBase.wide_mono X₀.g Periods.plane X₀.M (by norm_num : (21:ℝ) ≤ 22)
        (Finset.Subset.refl ({o}:Finset Lattice))).trans hshort
    have hbuf := (retained_window_buffer X₀ (⟨0,0,0⟩ : BulkPart ℝ n) hG.read.grid
      ((by norm_num : (2:ℝ) ≤ 100).trans (hJ.trans hX.range.2)) Y).near o ho
    have H := hnear o h21 Z hZ hbuf.2
    exact ⟨origin_calm_jet_transfer X₀ Y o B L Z J hG.read.grid hG.read.side hKu hu hL
      (margins Z hZ) _ _ _ H.1 H.2.1 H.2.2.1,H.2.2.2⟩
  refine ⟨fun o ho Z hZ => (near o ho Z hZ).1.1,
    fun o ho Z hZ => (near o ho Z hZ).1.2.1,fun o ho Z hZ => (near o ho Z hZ).1.2.2,
    fun o ho Z hZ => (near o ho Z hZ).2,?_,hcoef⟩
  intro Z hZ
  have hz : Periods.plane.SmoothLe 8 X₀.u' Y E (fun _ : Config Lattice n => (0:ℝ)) 0 := by
    refine ⟨fun _ _ _ _ => contDiffAt_const,fun _ => 0,by simp,?_⟩
    intro m hₘ V hV A hdir
    cases m <;> simp
  exact Tools.smoothLe_congr_test hu hz (fun V hV =>
    (calm_repeat_identity X₀ Y B L Z hG.read.grid hG.read.side hKu hL Y V
      (margins Z hZ V hV)).symm)

end SigmaModel.WindowRetained
