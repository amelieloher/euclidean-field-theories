module

public import SigmaModel.Proofs.Step.WindowRetained.CommonMatrixNumerator
public import SigmaModel.Proofs.Step.WindowRetained.CommonLocalGather
public import SigmaModel.Proofs.Step.WindowRetained.CommonOldRead
public import SigmaModel.Proofs.Step.WindowRetained.RestrictedExpoRead
public import SigmaModel.Proofs.Step.LowExpansion.EndpointNumerator

/-! The common-pole numerator for a second inner origin, LowWindowRetainedBound,
L2036–L2048. Generalizes the corresponding numerator identity in this repository's
SigmaModel.Proofs.Step.LowExpansion.EndpointNumerator. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {Y o₀ : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
local notation "J" => cutFormal (X₀.shortIn n) (X₀.M/1000)
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "s" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "R" => matrixBlocks X₀ Y
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (hsym : (false,false,false) ∈ X₀.sym)
  (hu : 0 < X₀.u)
  (hshort : ∀ o ∈ matrixBlocks X₀ Y, ∀ e : EdgeOf Lattice,
    endWeight X₀.g Periods.plane Periods.plane e o ≠ 0 →
      ‖Periods.plane.diff
        ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calmState B V Z).q e‖ ≤ X₀.u/2)
  (hY : wide X₀.g Periods.plane X₀.M 21 {o₀} ⊆ Periods.plane.ball X₀.M' Y)
  (hM : 400 ≤ X₀.M)

include D h hsym hu hshort hY hM in
theorem endpoint_high_numerator (hb : 0 < X₀.b) :
    X₀.eps^2 * restrictedExpo X s 1 (Periods.plane.ball X₀.M' Y) o₀ = FormalInput.highNumerator
        J (readLegs X₀ Y V (B := B) Z) o₀ X₀.eps -
      oldTail I (readLegs X₀ Y V (B := B) Z) o₀ (polyOrders.filter (·.1 = 2))
          (commonTailTemplates Z D hsym) X₀.eps := by
  have h20 : wide X₀.g Periods.plane X₀.M 20 {o₀} ⊆ Periods.plane.ball X₀.M' Y :=
    (IntegralBase.wide_mono X₀.g Periods.plane X₀.M
      (show (20:ℝ) ≤ 21 by norm_num) (Finset.Subset.refl ({o₀}:Finset Lattice))).trans hY
  rw [restrictedExpo_plane_eq X s 1 _ o₀ h20]
  simp only [Fin.val_one,Fin.castSucc_one,show (1 : Fin 2) ≠ 0 by decide,ite_false,zero_add,
    Nat.reduceAdd]
  rw [mul_add,matrix_numerator_high Z D h hY hb,
    old_numerator_gather Z D h hsym hu hshort hY hM 2 hb]
  rw [cut_high_fields]
  unfold FormalInput.oldHigh
  ring

include D h hsym hu hshort hY hM in
theorem endpoint_total_numerator (hS : FiniteFieldStencils I) (hb : 0 < X₀.b) :
    X₀.eps^2 * (restrictedExpo X s 0 (Periods.plane.ball X₀.M' Y) o₀ + restrictedExpo X s 1
        (Periods.plane.ball X₀.M' Y) o₀) =
      FormalInput.pathNumerator J (readLegs X₀ Y V (B := B) Z) o₀ X₀.eps -
        oldTail I (readLegs X₀ Y V (B := B) Z) o₀ polyOrders (commonTailTemplates Z D hsym)
            X₀.eps := by
  have h2 : wide X₀.g Periods.plane X₀.M 2 {o₀} ⊆ Periods.plane.ball X₀.M' Y :=
    (IntegralBase.wide_mono X₀.g Periods.plane X₀.M (show (2:ℝ) ≤ 21 by norm_num)
      (Finset.Subset.refl ({o₀}:Finset Lattice))).trans hY
  have hl := local_numerator_read Z D h h2 hb
  have hm := matrix_numerator_total Z D h hY hS hb
  have hp₀ := old_numerator_gather Z D h hsym hu hshort hY hM 1 hb
  have hp₁ := old_numerator_gather Z D h hsym hu hshort hY hM 2 hb
  have hsplit := polyOrders_split (fun p => X₀.eps^(2+2*p.1-2*p.2) *
      ∑' x, (J).siteWeight o₀ x • ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        (J).poly p.1 p.2 r • FormalInput.pathPoly J (readLegs X₀ Y V (B := B) Z) x r X₀.eps)
  have htail : oldTail I (readLegs X₀ Y V (B := B) Z) o₀ (polyOrders.filter (·.1 = 1))
      (commonTailTemplates Z D hsym) X₀.eps +
      oldTail I (readLegs X₀ Y V (B := B) Z) o₀ (polyOrders.filter (·.1 = 2))
          (commonTailTemplates Z D hsym) X₀.eps =
        oldTail I (readLegs X₀ Y V (B := B) Z) o₀ polyOrders (commonTailTemplates Z D hsym)
            X₀.eps := by
    unfold oldTail
    exact polyOrders_split _
  have h20 : wide X₀.g Periods.plane X₀.M 20 {o₀} ⊆ Periods.plane.ball X₀.M' Y :=
    (IntegralBase.wide_mono X₀.g Periods.plane X₀.M
      (show (20:ℝ) ≤ 21 by norm_num) (Finset.Subset.refl ({o₀}:Finset Lattice))).trans hY
  rw [restrictedExpo_plane_eq X s 0 _ o₀ h20,restrictedExpo_plane_eq X s 1 _ o₀ h20]
  simp only [Fin.val_zero,Fin.val_one,Fin.castSucc_zero,Fin.castSucc_one,ite_true,
    show (1 : Fin 2) ≠ 0 by decide,ite_false,zero_add,Nat.reduceAdd]
  rw [cut_numerator_fields]
  unfold FormalInput.pathOld
  simp only [smul_eq_mul] at hl hm hp₀ hp₁ hsplit htail ⊢
  linear_combination hl+hm+hp₀+hp₁-hsplit-htail



end SigmaModel.WindowRetained.CommonRead
