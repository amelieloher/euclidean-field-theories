module

public import SigmaModel.Proofs.Step.WindowRetained.WindowSetup
public import SigmaModel.Proofs.Step.WindowRetained.FormalOriginCumulants
public import SigmaModel.Proofs.Step.WindowRetained.CumulantError
public import SigmaModel.Proofs.Step.WindowRetained.NearFarSum

/-! Assemble the three integrated error estimates into the actual gathered
retained logarithm, LowWindowRetainedBound, L2012–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory CommonRead

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)
  (L : Finset (StepLabel Lattice Lattice))

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "W" => lowMomentWindow X₀ Y
local notation "B" => paddedRegion (X) Y
local notation "E" => Periods.plane.bondsIn P
local notation "μ" => StepOn.noise X n B ∅
local notation "J" => StepOn.windowLegs X W

theorem real_cumulant_assembly (hP : FormalWindowPolynomial.Stmt)
    (hW : RegionalWickData n X₀) (hn : 0 < n) (hu : 0 < X₀.u')
    (H : WindowSetup (n := n) X₀ Y L) (A C D : ℝ)
    (h₁ : Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      (∫ z, originFirst X B P Y L Y 0 V z+originFirst X B P Y L Y 1 V z ∂μ) -
        ∫ z, windowFormalValue Y B z Y J 6 V ∂μ) A)
    (h₂ : Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      (∑ o ∈ P, integralCovariance μ (originFirst X B P Y L Y 0 V)
        (originFirst X B P Y L o 0 V)) -
      ∑ o ∈ W, formalCovSum X₀ Y B W o V) C)
    (h₃ : Periods.plane.SmoothLe 8 X₀.u' Y E
      (fun V => ∫ z, originRepeat X B P Y L Y V z ∂μ) D) :
    LowWindowRetained X 8 Y W (A+C/2+D/2) := by
  unfold LowWindowRetained
  apply cumulant_error hu h₁ h₂ h₃
  · intro V hV
    have hPB := gather_subset_padding (n := n) X₀ Y
    have hcommon := common_region_extension X Y B P V hPB hn (fun C hC hS V => H.region.region C
        B V hC hS) hV
    have hi := fun a ha => (H.integrability.label a ha).integrable V hV
    have hip := fun a ha b hb => (H.integrability.product a ha b hb).integrable V hV
    have hsep (a : StepLabel Lattice Lattice) (ha : a ∈ L) (hoa : a.order = 2)
        (b : StepLabel Lattice Lattice) (hb : b ∈ L) (hob : b.order = 2)
        (hd : Disjoint ((X).supp a) ((X).supp b)) := by
      have hh := H.integrability.separation a ha hoa b hb hob hd V hV
      exact sub_eq_zero.mp hh
    have hread := gather_output_congr X Y V (constantExtension P Y V) L H.labels hV
      (fun y hy => (constantExtension_agree P Y V y hy).symm) H.region.locality
    have hread' : TermFamily.gather Periods.plane X₀.M' ((X).lowOut-(X).smoothSingles) Y P E V =
      TermFamily.gather Periods.plane X₀.M' ((X).lowOut-(X).smoothSingles) Y P E
        (constantExtension P Y V) := hread
    change -TermFamily.gather Periods.plane X₀.M' ((X).lowOut-(X).smoothSingles) Y P E V = _
    rw [hread']
    exact physical_origin_cumulants X B Y L V hcommon H.labels hi hip hsep
  · intro V _
    exact formal_origin_cumulants X₀ Y B W hP (free_window_subset_padding X₀ Y)
      H.complete H.gaussian hW V

end SigmaModel.WindowRetained
