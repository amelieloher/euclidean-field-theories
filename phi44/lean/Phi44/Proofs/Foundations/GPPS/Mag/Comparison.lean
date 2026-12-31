module

public import Phi44.Statements.Foundations.Fnd.GPPS.Magnetisation
import all Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass

/-! # Finite-volume switching comparisons for the magnetisation criterion -/

open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS

private theorem tangledSum_one {g lam : ℝ} {U : Finset Site} {K : Edge (Option Site) → ℝ≥0}
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) (A B : Moment Site)
    (ghost ghost' : Bool) (hoff : ∀ z ∉ U, B z = 0) :
    tangledSum g lam ρ U U ghost ghost' K A B (fun _ => 1) =
      currentMass g lam U ghost K A * currentMass g lam U ghost' K B := by
  unfold tangledSum currentMass
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr fun m => ?_
  by_cases hn : currentWeight g lam U ghost K A n = 0
  · simp [hn]
  by_cases hm : currentWeight g lam U ghost' K B m = 0
  · simp [hm]
  have hsum := Phi44.Proofs.GPPS.Switch.sum_tanglingWeight (Finset.Subset.refl U) hoff hρ hn hm
  simp only [mul_one, hsum]

/-- Switching in two copies with the same positive exterior gives the lower
bound on the two-point current mass by the product of the one-point masses. -/
public theorem plus_mass_comparison (hSwitch : GPPSTangledSwitching.Stmt)
    {g lam : ℝ} (hg : 0 < g) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (U : Finset Site) (K : Edge (Option Site) → ℝ≥0) (A B : Moment Site)
    (hoff : ∀ z ∉ U, B z = 0) :
    currentMass g lam U true K A * currentMass g lam U true K B ≤
      currentMass g lam U true K (A + B) * currentMass g lam U true K 0 := by
  classical
  have hs := (hSwitch g hg lam).2.2.2 ρ hρ Site U U (Finset.Subset.refl U)
    true true K A B (fun _ => rfl) (fun h => Bool.noConfusion h) hoff (fun h => Bool.noConfusion h)
    (fun _ => 1) (fun _ _ _ _ _ _ => rfl) ⟨1, fun _ => le_rfl⟩
  rw [← tangledSum_one hρ A B true true hoff,
    ← tangledSum_one hρ (A + B) 0 true true (fun _ _ => rfl), hs.2.2]
  unfold tangledSum
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun m =>
    mul_le_mul_right (ENNReal.tsum_le_tsum fun τ => ?_) _
  apply mul_le_mul_right
  dsimp only
  split
  · exact le_rfl
  · exact zero_le

private theorem tangledSum_add {g lam : ℝ} {ρ : TanglingFamily} {U : Finset Site}
    {ghost ghost' : Bool} {K : Edge (Option Site) → ℝ≥0} {A B : Moment Site}
    (F H : TangledPair Site → ℝ≥0∞) :
    tangledSum g lam ρ U U ghost ghost' K A B (fun q => F q + H q) =
      tangledSum g lam ρ U U ghost ghost' K A B F +
      tangledSum g lam ρ U U ghost ghost' K A B H := by
  simp only [tangledSum, mul_add, ENNReal.tsum_add]

/-- Equation (6.1) before normalization. The mass excluded by the pairing
test is the difference of the two products of finite current masses. -/
public theorem mixed_mass_gap (hExpand : GPPSCurrentExpansion.Stmt)
    (hSwitch : GPPSTangledSwitching.Stmt)
    {g lam : ℝ} (hg : 0 < g) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (U : Finset Site) (K : Edge (Option Site) → ℝ≥0) (B : Moment Site)
    (hoff : ∀ z ∉ U, B z = 0) (hEven : Even (∑ z ∈ U, B z)) :
    let G q := uncolouredGraph U true q B 0
    let bad q := @ite ℝ≥0∞ (TangledPairing U false 0 B (G q).adj) (Classical.propDecidable _) 0 1
    (tangledSum g lam ρ U U true false K B 0 bad).toReal =
      (currentMass g lam U true K B * currentMass g lam U false K 0).toReal -
      (currentMass g lam U true K 0 * currentMass g lam U false K B).toReal := by
  classical
  intro G bad
  let good q := if TangledPairing U false 0 B (G q).adj then (1 : ℝ≥0∞) else 0
  have hs := (hSwitch g hg lam).2.2.2 ρ hρ Site U U (Finset.Subset.refl U)
    true false K 0 B (fun _ => rfl) (fun h => Bool.noConfusion h) hoff (fun _ => hEven)
    (fun _ => 1) (fun _ _ _ _ _ _ => rfl) ⟨1, fun _ => le_rfl⟩
  simp only [zero_add] at hs
  have he : tangledSum g lam ρ U U true false K B 0 good =
      currentMass g lam U true K 0 * currentMass g lam U false K B :=
    hs.2.2.symm.trans (tangledSum_one hρ 0 B true false hoff)
  have hgood : tangledSum g lam ρ U U true false K B 0 good < ⊤ := hs.2.1
  have hbad : tangledSum g lam ρ U U true false K B 0 bad < ⊤ :=
    Phi44.Proofs.GPPS.Switch.tangledSum_lt_top hExpand hg (Finset.Subset.refl U)
      (fun _ _ => rfl) hρ bad (C := 1) (fun q => by unfold bad; split <;> simp)
  have hsum : (fun q => bad q + good q) = fun _ => 1 := by
    funext q
    unfold bad good
    by_cases h : TangledPairing U false 0 B (G q).adj <;> simp [h]
  have hadd := tangledSum_add (g := g) (lam := lam) (ρ := ρ) (U := U) (K := K) (A := B) (B := 0)
    (ghost := true) (ghost' := false) bad good
  rw [hsum, tangledSum_one hρ B 0 true false (fun _ _ => rfl)] at hadd
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hbad.ne hgood.ne, he] at hreal
  linarith

end Phi44.Proofs.GPPSMag
