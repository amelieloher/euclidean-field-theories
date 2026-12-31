module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixNumerator
public import SigmaModel.Proofs.Step.LowExpansion.LocalGather
public import SigmaModel.Proofs.Step.LowExpansion.OldNumeratorRead
public import SigmaModel.Proofs.Step.LowExpansion.ExpoReadout

/-! Exact common-pole numerator comparison, including the retained displacement tail
(L2038–L2061). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

theorem polyOrders_split (f : ℕ × ℕ → ℝ) :
    (∑ p ∈ polyOrders.filter (·.1 = 1), f p) +
      (∑ p ∈ polyOrders.filter (·.1 = 2), f p) = ∑ p ∈ polyOrders, f p := by
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 = 1 ∨ p.1 = 2 := by
    simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hp' with h | h <;> simp [h]

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
local notation "J" => cutFormal (X₀.shortIn n) (X₀.M/1000)
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "R" => matrixBlocks X₀ Y
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (hsym : (false,false,false) ∈ X₀.sym)
  (hu : 0 < X₀.u)
  (hshort : ∀ o ∈ matrixBlocks X₀ Y, ∀ e : EdgeOf Lattice,
    endWeight X₀.g Periods.plane Periods.plane e o ≠ 0 →
      ‖Periods.plane.diff
        ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calmState B V Z).q e‖ ≤ X₀.u/2)
  (hY : wide X₀.g Periods.plane X₀.M 21 {Y} ⊆ Periods.plane.ball X₀.M' Y)
  (hM : 400 ≤ X₀.M)

include D h hsym hu hshort hY hM in
theorem endpoint_high_numerator (hb : 0 < X₀.b) :
    X₀.eps^2 * (X).lowExpo st 1 Y = FormalInput.highNumerator J
        (readLegs X₀ Y V (B := B) Z) Y X₀.eps -
      oldTail I (readLegs X₀ Y V (B := B) Z) Y (polyOrders.filter (·.1 = 2))
          (tailTemplates Z D hsym) X₀.eps := by
  have hlow := lowExpo_plane X₀ V Y B Z 1
  dsimp only at hlow
  rw [hlow]
  simp only [Fin.val_one,Fin.castSucc_one,show (1 : Fin 2) ≠ 0 by decide,ite_false,zero_add,
    Finset.sum_add_distrib]
  rw [mul_add,matrix_numerator_high Z D h hY hb,
    old_numerator_gather Z D h hsym hu hshort hY hM 2 hb]
  rw [cut_high_fields]
  unfold FormalInput.oldHigh
  ring

include D h hsym hu hshort hY hM in
theorem endpoint_total_numerator (hS : FiniteFieldStencils I) (hb : 0 < X₀.b) :
    X₀.eps^2 * ((X).lowExpo st 0 Y + (X).lowExpo st 1 Y) =
      FormalInput.pathNumerator J (readLegs X₀ Y V (B := B) Z) Y X₀.eps -
        oldTail I (readLegs X₀ Y V (B := B) Z) Y polyOrders (tailTemplates Z D hsym) X₀.eps := by
  have h2 := (IntegralBase.wide_mono (X).g (X).T' (X).M (show (2:ℝ) ≤ 21 by norm_num)
    (Finset.Subset.refl _)).trans hY
  have hl := local_numerator_read Z D h h2 hb
  have hm := matrix_numerator_total Z D h hY hS hb
  have hp₀ := old_numerator_gather Z D h hsym hu hshort hY hM 1 hb
  have hp₁ := old_numerator_gather Z D h hsym hu hshort hY hM 2 hb
  have hsplit := polyOrders_split (fun p => X₀.eps^(2+2*p.1-2*p.2) *
      ∑' x, (J).siteWeight Y x • ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        (J).poly p.1 p.2 r • FormalInput.pathPoly J (readLegs X₀ Y V (B := B) Z) x r X₀.eps)
  have htail : oldTail I (readLegs X₀ Y V (B := B) Z) Y (polyOrders.filter (·.1 = 1))
      (tailTemplates Z D hsym) X₀.eps +
      oldTail I (readLegs X₀ Y V (B := B) Z) Y (polyOrders.filter (·.1 = 2))
          (tailTemplates Z D hsym) X₀.eps =
        oldTail I (readLegs X₀ Y V (B := B) Z) Y polyOrders (tailTemplates Z D hsym) X₀.eps := by
    unfold oldTail
    exact polyOrders_split _
  have hlow₀ := lowExpo_plane X₀ V Y B Z 0
  have hlow₁ := lowExpo_plane X₀ V Y B Z 1
  dsimp only at hlow₀ hlow₁
  rw [hlow₀,hlow₁]
  simp only [Fin.val_zero,Fin.val_one,Fin.castSucc_zero,Fin.castSucc_one,ite_true,
    show (1 : Fin 2) ≠ 0 by decide,ite_false,zero_add,Finset.sum_add_distrib]
  rw [cut_numerator_fields]
  unfold FormalInput.pathOld
  simp only [smul_eq_mul] at hl hm hp₀ hp₁ hsplit htail ⊢
  linear_combination hl+hm+hp₀+hp₁-hsplit-htail

end SigmaModel.LowExpansionAux
