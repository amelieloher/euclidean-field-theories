module

public import SigmaModel.Proofs.Cost.TraceLow.Hat
public import SigmaModel.Proofs.Cost.TraceLow.Subdivision
public import SigmaModel.Proofs.Cost.TraceLow.Radius

/-! Pointwise trace comparison, using the two graph projections and Young's
inequality at L5119–L5131. -/

public section

open MeasureTheory

namespace SigmaModel.CostTraceLow

open FormCalc

variable {n R : ℕ}

/-- Addition of component fields commutes with the conditional residual. -/
theorem boxPair_add_mem (β h : ℝ) (Q : Finset (Site R R))
    (U V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (η : Config (Site R R) n)
    (hU : MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η))
    (hV : MemLp (fun q => arr (boxArr Q V η q)) 2 (condLaw β Q η)) :
    boxPair β h Q (U + V) η = boxPair β h Q U η + boxPair β h Q V η := by
  have he : boxArr Q (U + V) η = fun q => boxArr Q U η q + boxArr Q V η q := rfl
  simp only [boxPair, boxCls, he, cls_add hU hV, minPair, ← map_add]
  congr 1
  apply WithLp.ofLp_injective
  simp

theorem rotation_memLp (hn : 0 < n) (β : ℝ) (Q S : Finset (Site R R))
    (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site R R) n) :
    MemLp (fun q => arr (boxArr Q (rotationOn S A) η q)) 2 (condLaw β Q η) := by
  have : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw hn β Q η
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h : Continuous (fun q => arr (boxArr Q (rotationOn S A) η q)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Idx Q n 1 => ℝ)).comp
    apply continuous_pi
    intro I
    change Continuous (fun q : Config Q n =>
      ((Real.sqrt (Nat.factorial 1 : ℝ))⁻¹ : ℝ) *
        rotationOn S A (glue Q q η) (fun k => ((I k).1, (I k).2)))
    let I' : Idx (Site R R) n 1 := fun k => ((I k).1, (I k).2)
    exact continuous_const.mul (((continuous_apply I').comp
      (rotationOn_continuous S A)).comp (continuous_glue Q η))
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem rotation_split (Q S : Finset (Site R R)) (hS : S ⊆ Q)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    rotationOn Q A = rotationOn S A + rotationOn (Q \ S) A := by
  funext η I
  classical
  by_cases h : (I 0).1 ∈ S
  · have h' := hS h
    simp [rotationOn, rotArr, oneArr, h, h']
  · simp [rotationOn, rotArr, oneArr, h]

/-- Trace comparison before the last moment estimate. The path and loss fields
are read after the forward mean. -/
theorem trace_comparison (hn : 0 < n) {β h r e : ℝ}
    (hβ : 0 < β) (hh : 0 < h) (hr : 0 < r) (he : 0 < e)
    (Q S : Finset (Site R R)) (hS : S ⊆ Q)
    (W V : (Fin n × Fin n) → Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (hsplit : ∀ p ∈ planes n, rotationOn S (planeGen p.1 p.2) = W p + V p)
    (η : Config (Site R R) n)
    (hW : ∀ p ∈ planes n, MemLp (fun q => arr (boxArr Q (W p) η q)) 2 (condLaw β Q η))
    (hV : ∀ p ∈ planes n, MemLp (fun q => arr (boxArr Q (V p) η q)) 2 (condLaw β Q η)) :
    tracePart β h Q Q η ≤
      (1 + e) ^ 2 * (∑ p ∈ planes n, ‖boxCls β Q (W p) η‖ ^ 2) +
        (1 + e) * (1 + e⁻¹) * (∑ p ∈ planes n, ‖(boxPair β r Q (V p) η).fst‖ ^ 2) +
        (1 + e) * (r / h) ^ 2 * tracePart β r Q S η +
        (1 + e⁻¹) * tracePart β h Q (Q \ S) η := by
  have houter (p : Fin n × Fin n) :
      ‖boxPair β h Q (rotationOn Q (planeGen p.1 p.2)) η‖ ^ 2 ≤
        (1 + e) * ‖boxPair β h Q (rotationOn S (planeGen p.1 p.2)) η‖ ^ 2 +
        (1 + e⁻¹) * ‖boxPair β h Q (rotationOn (Q \ S) (planeGen p.1 p.2)) η‖ ^ 2 := by
    rw [rotation_split Q S hS, boxPair_add_mem β h Q _ _ η
      (rotation_memLp hn β Q S _ η) (rotation_memLp hn β Q (Q \ S) _ η)]
    exact norm_add_sq_le _ _ he
  have hinner (p : Fin n × Fin n) (hp : p ∈ planes n) :
      ‖boxPair β h Q (rotationOn S (planeGen p.1 p.2)) η‖ ^ 2 ≤
        (1 + e) * ‖boxCls β Q (W p) η‖ ^ 2 +
          (1 + e⁻¹) * ‖(boxPair β r Q (V p) η).fst‖ ^ 2 +
          (r / h) ^ 2 * ‖boxPair β r Q (rotationOn S (planeGen p.1 p.2)) η‖ ^ 2 := by
    have hcomp := radius_comparison (boxCls β Q (rotationOn S (planeGen p.1 p.2)) η)
      (div_pos hr (Real.sqrt_pos.2 hβ)) (div_pos hh (Real.sqrt_pos.2 hβ))
    dsimp only at hcomp
    have heq : (r / Real.sqrt β) / (h / Real.sqrt β) = r / h := by
      field_simp
    rw [heq] at hcomp
    refine hcomp.trans (add_le_add ?_ le_rfl)
    change ‖(boxPair β r Q (rotationOn S (planeGen p.1 p.2)) η).fst‖ ^ 2 ≤ _
    rw [hsplit p hp, boxPair_add_mem β r Q _ _ η (hW p hp) (hV p hp)]
    refine (norm_add_sq_le (boxPair β r Q (W p) η).fst
      (boxPair β r Q (V p) η).fst he).trans ?_
    gcongr
    exact boxPair_fst_le β r Q (W p) η
  have hsum₁ := Finset.sum_le_sum (s := planes n) (fun p _ => houter p)
  have hsum₂ := Finset.sum_le_sum (s := planes n) hinner
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum₁ hsum₂
  unfold tracePart
  nlinarith only [hsum₁, mul_le_mul_of_nonneg_left hsum₂ (by positivity : 0 ≤ 1 + e)]

end SigmaModel.CostTraceLow
