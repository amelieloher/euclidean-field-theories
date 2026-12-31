module

public import SigmaModel.Proofs.Exp.KineticExponent.Profiles
public import SigmaModel.Proofs.Exp.KineticExponent.Regroup
import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude
import SigmaModel.Proofs.Loc.Near.FrozenMasks

/-!
# Old polynomial exponent in KineticExponentIdentity (L1467, L1495)

The coefficient majorant follows the proof in sigma-model,
SigmaModel/Proofs/Exp/Marks/Integrability.lean.
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem polyShort (x : G) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    X.T.Short X.u (X.polyEdges r x) s.q ↔
      IsShort X.u (polyGraphOn X.sym r (toPlane (X.T.lift x))) (X.T.extend s.q) := by
  unfold Periods.Short StepOn.polyEdges IsShort
  constructor
  · intro hs e he
    rw [LocNear.plane_chord]
    exact hs _ (mem_image.mpr ⟨e, he, rfl⟩)
  · intro hs e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    simpa only [LocNear.plane_chord, Periods.projEdge] using hs f hf

@[expose] noncomputable def polyValue (p : ℕ × ℕ) (x : G)
    (r : Fin p.2 → Site 0 0 × Site 0 0) : ℝ :=
  X.poly p.1 p.2 r * if IsShort X.u (polyGraphOn X.sym r (toPlane (X.T.lift x)))
    (X.T.extend s.q) then polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend s.q) else 0

private theorem polySummable {σ : ℕ → ℕ → ℝ} {C : ℝ} (hC : CoefBound X.poly σ C)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (x : G) : Summable (polyValue X s p x) := by
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) := |X.poly p.1 p.2 r| * displacementFactor r ^ 3
  have hW : Summable W := by
    refine summable_of_sum_le (c := C) (fun r => ?_) fun S => ?_
    · have := displacement_one_le r
      positivity
    · refine (Finset.sum_le_sum fun r _ => ?_).trans ((hC p hp).2 S)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (displacement_cubed_le r (hC p hp).1.le).trans
      apply le_add_of_nonneg_right
      split <;> positivity
  apply Summable.of_norm
  refine (hW.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
  dsimp only [polyValue, W]
  rw [norm_mul, Real.norm_eq_abs, mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split_ifs
  · rw [Real.norm_eq_abs]
    exact (polyTermOn_bound X.sym r _ _).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (displacement_one_le r) (by decide)) (by norm_num))
  · rw [norm_zero]
    have := displacement_one_le r
    positivity

private theorem polyKey [Fintype G'] {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (hC : CoefBound X.poly σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders) (x : G)
    (hm : ∀ E, X.graphMask s E = if X.T.Short X.u E s.q then 1 else 0) :
    (∑ P : Finset G', ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then
        X.poly p.1 p.2 r * X.graphMask s (X.polyEdges r x) *
          polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend s.q) else 0) =
      ∑' r, polyValue X s p x r := by
  rw [← sum_tsum_by_key (polyValue X s p x)
    (fun r => blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)))
    (polySummable X s hC p hp x)]
  apply sum_congr rfl
  intro P _
  apply tsum_congr
  intro r
  rw [hm, polyShort]
  unfold polyValue
  split_ifs <;> ring

theorem poly_regroup [Fintype G] [Fintype G'] {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (hC : CoefBound X.poly σ C) (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hm : ∀ E, X.graphMask s E = if X.T.Short X.u E s.q then 1 else 0) (j : ℕ) :
    (∑ o : G', ∑ P : Finset G', X.polyExp s j o P) =
      -∑ p ∈ polyOrders.filter (·.1 = j), X.b ^ ((p.2 : ℤ) - p.1) *
        ∑ x : G, ∑' r, polyValue X s p x r := by
  unfold StepOn.polyExp
  simp only [sum_neg_distrib]
  congr 1
  simp_rw [sum_comm (t := polyOrders.filter (·.1 = j))]
  apply sum_congr rfl
  intro p hp
  simp_rw [← mul_sum]
  congr 1
  calc
    _ = ∑ o : G', ∑ x ∈ X.sites {o}, ∑' r, polyValue X s p x r := by
      apply sum_congr rfl
      intro o _
      rw [sum_comm]
      exact sum_congr rfl fun x _ => polyKey X s hC p (mem_filter.mp hp).1 x hm
    _ = _ := by
      have hsites (o : G') : X.sites {o} =
          Finset.univ.filter (fun x => X.T.blockOf X.g X.T' x = o) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_sites_singleton X hg hc]
      simp_rw [hsites]
      exact sum_fiberwise Finset.univ _ _

end SigmaModel.KineticExponentIdentity
