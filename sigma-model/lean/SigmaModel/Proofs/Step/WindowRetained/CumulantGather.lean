module

public import SigmaModel.Proofs.Step.WindowRetained.CumulantSum
public import SigmaModel.Proofs.Step.WindowRetained.OrdinaryGather
public import SigmaModel.Proofs.Step.WindowRetained.FirstPowers

/-! The retained cumulant identity with the diagonal correction, LowWindowRetainedBound,
L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The negative of the gathered low logarithm is the first-power sum, half the
ordered covariance sum, and the diagonal repetition correction. -/
theorem gather_cumulants (Y : G') (B : Finset G') (V : Config G' n)
    (h : CommonRegion X (X.T'.ball X.M' Y) B V)
    (L : Finset (StepLabel G G'))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ X.T'.ball X.M' Y) :
    let P := X.T'.ball X.M' Y;
    let E := X.T'.bondsIn P;
    let F := L.filter IsOrdinaryFirst;
    let A := L.filter (fun a => a.order = 2);
    -((X.lowOut - X.smoothSingles).gather X.T' X.M' Y P E V) =
      (∑ a ∈ F, (X.anchor a Y : 𝕜) * factorMean X B V a) +
        (2 : 𝕜)⁻¹ * (∑ p ∈ A ×ˢ A, (X.anchor p.1 Y : 𝕜) *
          (connectedJoint X B V p.1 p.2 - factorMean X B V p.1 * factorMean X B V p.2)) +
        (2 : 𝕜)⁻¹ * ∑ a ∈ A, (X.anchor a Y : 𝕜) *
          ((2 : 𝕜) * factorMean X B V (repeatedLabel a) - connectedJoint X B V a a) := by
  classical
  dsimp only
  let P := X.T'.ball X.M' Y
  let E := X.T'.bondsIn P
  let F := L.filter IsOrdinaryFirst
  let A := L.filter (fun a => a.order = 2)
  let w (a : StepLabel G G') : 𝕜 := X.anchor a Y
  let m := factorMean X B V
  let J := connectedJoint X B V
  let D := fun a => (2 : 𝕜) * m (repeatedLabel a)
  let c := fun a b => (if a ≠ b then J a b else 0) - m a * m b
  have hc (a b : StepLabel G G') : c a b = c b a := by
    by_cases he : a = b
    · subst b
      rfl
    · simp [c, he, Ne.symm he, J, connectedJoint_comm, mul_comm]
  have hF : (∑ a ∈ F, singleValue X.selections Y V a) = ∑ a ∈ F, w a * m a := by
    apply sum_congr rfl
    intro a ha
    exact single_value_mean h Y a ((hL a).mp (mem_filter.mp ha).1).1
      ((hL a).mp (mem_filter.mp ha).1).2
  have hA : (∑ a ∈ A, singleValue X.selections Y V (repeatedLabel a)) =
      ∑ a ∈ A, w a * m (repeatedLabel a) := by
    apply sum_congr rfl
    intro a ha
    have ho := repeated_label_order (mem_filter.mp ha).2
    have hsa : X.supp (repeatedLabel a) ⊆ P := by
      rw [repeated_label_supp]
      exact ((hL a).mp (mem_filter.mp ha).1).2
    rw [single_value_mean h Y _ (by omega) hsa, repeated_label_anchor]
  have hp : (∑ p ∈ A ×ˢ A, pairValue X.selections Y V p) =
      ∑ p ∈ A ×ˢ A, ((w p.1 + w p.2) / 2) * c p.1 p.2 := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    rw [pair_value_connected h Y p.1 p.2 (mem_filter.mp ha).2 (mem_filter.mp hb).2
      ((hL _).mp (mem_filter.mp ha).1).2 ((hL _).mp (mem_filter.mp hb).1).2]
    simp only [w, c, m, J, RCLike.ofReal_add, RCLike.ofReal_div, RCLike.ofReal_ofNat]
  change -(TermFamily.gather X.T' X.M' (X.lowOut - X.smoothSingles) Y P E V) = _
  rw [gather_ordinary X Y V L hL h.short, single_split X P L hL Y V,
    hF, hA, pair_sum_order_two X L Y V, hp, sum_pair_anchor A w c hc]
  have hdiag := pair_diagonal A w m D J
  change (∑ a ∈ A, w a * D a) + (∑ p ∈ A ×ˢ A, w p.1 * c p.1 p.2) = _ at hdiag
  have hd : (∑ a ∈ A, w a * D a) = 2 * ∑ a ∈ A, w a * m (repeatedLabel a) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    dsimp [D]
    ring
  rw [hd] at hdiag
  have h2 : (2 : 𝕜) ≠ 0 := by norm_num
  calc
    _ = (∑ a ∈ F, w a * m a) + (2 : 𝕜)⁻¹ *
        ((2 : 𝕜) * (∑ a ∈ A, w a * m (repeatedLabel a)) +
          ∑ p ∈ A ×ˢ A, w p.1 * c p.1 p.2) := by
          rw [mul_add, ← mul_assoc (2 : 𝕜)⁻¹ 2, inv_mul_cancel₀ h2, one_mul]
          ring
    _ = _ := by rw [hdiag, mul_add, add_assoc]

end SigmaModel.WindowRetained
