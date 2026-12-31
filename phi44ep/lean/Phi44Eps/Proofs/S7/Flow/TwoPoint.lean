module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S7.Flow.PinnedSums
import Phi44Eps.Proofs.S5.Comparison.Interaction
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S7.Flow.Signs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The two-point function under an insertion

Paper `paper/phi44eps.tex`, lines 1734–1738: `|V₁|(s) ≤ |V₁|(0)(1 + s |Q| |V₁|(s))` in every finite box, from e.ferro.compare2, and the bound that follows if `s |V₁|(0) |Q| < 1`. The number `|V₁|(s)` of a
box is finite, so it can be absorbed.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowEquations

variable {g : ℝ≥0∞} {b : ℝ}

/-- `A ≤ X + θA` with `θ < 1` and `A < ∞` gives `A ≤ X/(1-θ)`. -/
theorem le_of_absorb {A X θ : ℝ≥0∞} (hA : A ≠ ⊤) (hθ : θ < 1) (h : A ≤ X + θ * A) : A ≤ (1 - θ)⁻¹ * X := by
  have h0 : 1 - θ ≠ 0 := (tsub_pos_of_lt hθ).ne'
  have ht : 1 - θ ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have h1 : (1 - θ) * A ≤ X := by
    rw [ENNReal.sub_mul fun _ _ => hA, one_mul]
    exact tsub_le_iff_right.2 h
  calc A = (1 - θ)⁻¹ * ((1 - θ) * A) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
    _ ≤ _ := mul_le_mul_right h1 _

/-- For pairs the norm is `sup_a ∑_y G(a,y)`. -/
theorem cumulantNorm_one {μ : Measure Field} (h : ∀ x : Fin 2 → Site, signedCumulant μ x = pairMoment μ (x 0) (x 1)) :
    cumulantNorm μ 1 = ⨆ a : Site, ∑' y : Site, ENNReal.ofReal (pairMoment μ a y) := by
  rw [← pinnedSum_eq (0 : Fin 2) (by simp), pinnedSum]
  refine iSup_congr fun a => ?_
  rw [← (finTwoArrowEquiv Site).symm.tsum_eq, ENNReal.tsum_prod', tsum_eq_single a]
  · exact tsum_congr fun y => by simp [h]
  · intro c hc
    simp [hc]

/-- In a finite box all norms are finite. -/
theorem cumulantNorm_box_ne_top (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (m : ℕ) : cumulantNorm (boxLaw g b J Λ 0) m ≠ ⊤ := by
  have h : cumulantNorm (boxLaw g b J Λ 0) m ≤
      ∑ x ∈ Fintype.piFinset fun _ : Option (Fin m) => Λ, ENNReal.ofReal (signedCumulant (boxLaw g b J Λ 0) x) := by
    refine iSup_le fun a => ?_
    have h0 : ∀ x ∉ Fintype.piFinset fun _ : Option (Fin m) => Λ, ENNReal.ofReal (signedCumulant (boxLaw g b J Λ 0) x) = 0 := fun x hx => by
      rw [Fintype.mem_piFinset, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [FreeLaws.signedCumulant_boxLaw_of_notMem g b J hi, ENNReal.ofReal_zero]
    rw [← tsum_eq_sum (L := .unconditional _) h0]
    exact ENNReal.tsum_le_tsum fun x => by split_ifs <;> simp
  exact (h.trans_lt (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)).ne

private theorem ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) :=
  le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) s f

private theorem box_pair_nonneg (hgb : IsFerroParam g b) {J : Site → ℝ} (hJ : IsInteractionKernel J) (Λ : Finset Site) (x y : Site) :
    0 ≤ pairMoment (boxLaw g b J Λ 0) x y := by
  have h := box_nonneg (ι := Fin 2) hgb hJ Λ (by simp) (by simp) ![x, y]
  rwa [box_pair hgb.1] at h

private theorem box_pair_zero (hg : 0 < g) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {x y : Site} (h : x ∉ Λ ∨ y ∉ Λ) :
    pairMoment (boxLaw g b J Λ 0) x y = 0 := by
  have h1 := box_pair hg b J Λ ![x, y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [← h1]
  rcases h with h | h
  · exact FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := 0) h
  · exact FreeLaws.signedCumulant_boxLaw_of_notMem g b J (i := 1) h

/-- e.ferro.compare2 for the free laws in `Λ`, as laws of fields on `ℤ³`. -/
private theorem box_compare (hgb : IsFerroParam g b) {J J' : Site → ℝ} (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hle : ∀ z, J' z ≤ J z)
    (Λ : Finset Site) (x y : Site) :
    ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) x y) ≤ ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x y) +
      ∑' u : Site, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u) *
        ∑' v : Site, ENNReal.ofReal (J (u - v) - J' (u - v)) * ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) v y) := by
  by_cases hxy : x ∉ Λ ∨ y ∉ Λ
  · rw [box_pair_zero hgb.1 b J hxy, ENNReal.ofReal_zero]
    exact zero_le
  push Not at hxy
  obtain ⟨hx, hy⟩ := hxy
  obtain ⟨r, hr⟩ := FreeInequalities.exists_retract hx
  have hr' (z : Λ) : r z = z := Subtype.ext (hr z z.2)
  obtain ⟨-, -, h⟩ := interactionComparison Λ g b (kernelMatrix J Λ) (kernelMatrix J' Λ) hgb (isFerromagnetic_kernelMatrix hJ Λ)
    (isFerromagnetic_kernelMatrix hJ' Λ) fun u v => hle _
  have h2 := (h (r x) (r y)).2
  have e1 (u : Λ) : pairMoment (ferroLaw g b (kernelMatrix J' Λ) 0) (r x) u = pairMoment (boxLaw g b J' Λ 0) x u := by
    rw [FreeInequalities.pairMoment_boxLaw g b J' hr hx u.2, hr']
  have e2 (v : Λ) : pairMoment (ferroLaw g b (kernelMatrix J Λ) 0) v (r y) = pairMoment (boxLaw g b J Λ 0) v y := by
    rw [FreeInequalities.pairMoment_boxLaw g b J hr v.2 hy, hr']
  rw [← FreeInequalities.pairMoment_boxLaw g b J hr hx hy, ← FreeInequalities.pairMoment_boxLaw g b J' hr hx hy] at h2
  simp only [e1, e2] at h2
  refine (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 h2)).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
  refine ((ofReal_sum_le _ _).trans (sum_le_sum fun _ _ => ofReal_sum_le _ _)).trans ?_
  calc ∑ u : Λ, ∑ v : Λ, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u * (kernelMatrix J Λ u v - kernelMatrix J' Λ u v) * pairMoment (boxLaw g b J Λ 0) v y)
      = ∑ u : Λ, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u) *
          ∑ v : Λ, ENNReal.ofReal (J (u - v) - J' (u - v)) * ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) v y) := by
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        change ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u * (J (u - v) - J' (u - v)) * pairMoment (boxLaw g b J Λ 0) v y) = _
        rw [ENNReal.ofReal_mul (mul_nonneg (box_pair_nonneg hgb hJ' Λ _ _) (sub_nonneg.2 (hle _))), ENNReal.ofReal_mul (box_pair_nonneg hgb hJ' Λ _ _), mul_assoc]
    _ ≤ ∑ u : Λ, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u) *
          ∑' v : Site, ENNReal.ofReal (J (u - v) - J' (u - v)) * ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) v y) := by
        refine sum_le_sum fun u _ => mul_le_mul_right ((ENNReal.sum_le_tsum _).trans ?_) _
        exact ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ Λ))) fun v : Site =>
          ENNReal.ofReal (J (u - v) - J' (u - v)) * ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) v y)
    _ ≤ _ := (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ Λ))) fun u : Site =>
          ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u) *
            ∑' v : Site, ENNReal.ofReal (J (u - v) - J' (u - v)) * ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) v y))

/-- **The two-point function in a box under an insertion** (line 1736), with the bound `X` for the interaction `J'`. -/
theorem box_norm_one_le (hgb : IsFerroParam g b) {J J' : Site → ℝ} (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hle : ∀ z, J' z ≤ J z)
    (Λ : Finset Site) {X : ℝ≥0∞} (hX : cumulantNorm (boxLaw g b J' Λ 0) 1 ≤ X) (hθ : X * ∑' z, ENNReal.ofReal (J z - J' z) < 1) :
    cumulantNorm (boxLaw g b J Λ 0) 1 ≤ (1 - X * ∑' z, ENNReal.ofReal (J z - J' z))⁻¹ * X := by
  refine le_of_absorb (cumulantNorm_box_ne_top g b J Λ 1) hθ ?_
  set A := cumulantNorm (boxLaw g b J Λ 0) 1 with hA
  rw [cumulantNorm_one (box_pair hgb.1 b J' Λ)] at hX
  rw [cumulantNorm_one (box_pair hgb.1 b J Λ)] at hA
  have hX' (x : Site) : ∑' y, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x y) ≤ X :=
    (le_iSup (fun a => ∑' y, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) a y)) x).trans hX
  have hA' (x : Site) : ∑' y, ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) x y) ≤ A := by
    rw [hA]
    exact le_iSup (fun a => ∑' y, ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) a y)) x
  conv_lhs => rw [hA]
  refine iSup_le fun x => (ENNReal.tsum_le_tsum fun y => box_compare hgb hJ hJ' hle Λ x y).trans ?_
  rw [ENNReal.tsum_add]
  refine add_le_add (hX' x) ?_
  rw [ENNReal.tsum_comm]
  calc ∑' u : Site, ∑' y : Site, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u) *
        ∑' v : Site, ENNReal.ofReal (J (u - v) - J' (u - v)) * ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) v y)
      ≤ ∑' u : Site, ENNReal.ofReal (pairMoment (boxLaw g b J' Λ 0) x u) * ((∑' z, ENNReal.ofReal (J z - J' z)) * A) := by
        refine ENNReal.tsum_le_tsum fun u => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        refine mul_le_mul_right ?_ _
        calc ∑' v : Site, ∑' y : Site, ENNReal.ofReal (J (u - v) - J' (u - v)) * ENNReal.ofReal (pairMoment (boxLaw g b J Λ 0) v y)
            ≤ ∑' v : Site, ENNReal.ofReal (J (u - v) - J' (u - v)) * A := ENNReal.tsum_le_tsum fun v => by
              rw [ENNReal.tsum_mul_left]
              exact mul_le_mul_right (hA' v) _
          _ = _ := by
              rw [ENNReal.tsum_mul_right]
              exact congrArg (· * A) ((Equiv.subLeft u).tsum_eq fun z => ENNReal.ofReal (J z - J' z))
    _ ≤ X * ((∑' z, ENNReal.ofReal (J z - J' z)) * A) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (hX' x) _
    _ = _ := (mul_assoc _ _ _).symm

end Phi44Eps.Proofs.FlowEquations
