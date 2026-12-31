module

public import SigmaModel.Proofs.Join.Lattice.Energy
public import SigmaModel.Statements.Join.Variation
public import SigmaModel.Statements.Join.Potential
public import SigmaModel.Statements.Join.Cutoff

/-!
# Summed bond drift for L2 and L3 (P2:L4158–4171).
Adapted from an earlier proof, lines 109–126,
193–223 and 288–366.
-/

public section

namespace SigmaModel.JoinLatticeProof

open Compact
open scoped RealInnerProductSpace

theorem ring_step (hb : JoinBoxShells.Stmt) {p r : ℕ} (hr : 1 ≤ r) (hp : JoinFits p r)
    (o x : Site p p) (i : Fin 2) :
    (x ∈ ball o (r - 1) → x + step p p i ∉ ball o (r - 1) → x + step p p i ∈ joinRing o r) ∧
    (x + step p p i ∈ ball o (r - 1) → x ∉ ball o (r - 1) → x ∈ joinRing o r) := by
  have hp' : JoinFits p (r - 1) := hp.imp id (by omega)
  have h1 := (hb p r hp o).1
  have h2 := (hb p (r - 1) hp' o).1
  have h3 := (hb p r hp o).2.2.2 x i
  constructor
  · intro ha hc
    refine Finset.mem_sdiff.2 ⟨?_, hc⟩
    rw [h2] at ha; rw [h1]; omega
  · intro ha hc
    refine Finset.mem_sdiff.2 ⟨?_, hc⟩
    rw [h2] at ha; rw [h1]; omega

theorem joinBond_comm (w z : Amb 3) : joinBond w z = joinBond z w := by
  rw [joinBond, joinBond, real_inner_comm]

theorem constantBoundary_drift (hv : JoinBondVariation.Stmt) (hb : JoinBoxShells.Stmt)
    {p r : ℕ} (hr : 1 ≤ r) (hpr : JoinFits p r)
    (o : Site p p) (Q₀ : Finset (Site p p)) (q v : Config (Site p p) 3)
    (c : Sph 3) (hq : ∀ x ∈ joinRing o r, q x = c)
    (hvq : ∀ x ∉ ball o (r - 1), v x = q x) :
    let P := ball o (r - 1)
    let χ : Site p p → ℝ := fun x => if x ∈ P then 1 else 0
    (∑ i : Fin 2, ∑ x ∈ bondsMeeting Q₀ i,
      joinSecond (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
        (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ))) ≤ 0 := by
  classical
  let P := ball o (r - 1)
  let χ : Site p p → ℝ := fun x => if x ∈ P then 1 else 0
  change (∑ i : Fin 2, ∑ x ∈ bondsMeeting Q₀ i,
    joinSecond (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
      (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ))) ≤ 0
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun x _ => ?_
  have hX : ∀ y, χ y ∈ Set.Icc (0:ℝ) 1 := fun x => by
    simp only [χ]; split_ifs <;> simp
  have key := hv c (v x) (v (x + step p p i)) (χ x) (χ (x + step p p i)) (hX _) (hX _)
  by_cases h1 : x ∈ P <;> by_cases h2 : x + step p p i ∈ P
  · refine key.2.1.trans ?_
    simp only [χ, h1, h2, ite_true]
    nlinarith [sq_nonneg (joinBond (v x : Amb 3) (v (x + step p p i)))]
  · have hz : v (x + step p p i) = c := by
      rw [hvq _ h2]; exact hq _ ((ring_step hb hr hpr o x i).1 h1 h2)
    refine (key.2.2 hz).trans_le ?_
    have := mul_nonneg (sq_nonneg (χ x))
      (sq_nonneg (joinBond (v x : Amb 3) (v (x + step p p i))))
    linarith
  · have hz : v x = c := by
      rw [hvq _ h1]; exact hq _ ((ring_step hb hr hpr o x i).2 h2 h1)
    have key' := (hv c (v (x + step p p i)) (v x) (χ (x + step p p i)) (χ x)
      (hX _) (hX _)).2.2 hz
    have e : (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
        (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ)) =
        (fun a τ => joinBond (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ)
          (joinCurve c (v x) a (χ x) τ)) := by
      funext a τ; exact joinBond_comm _ _
    rw [e, key']
    have := mul_nonneg (sq_nonneg (χ (x + step p p i)))
      (sq_nonneg (joinBond (v (x + step p p i) : Amb 3) (v x)))
    linarith
  · refine key.1.trans_le ?_
    simp [χ, h1, h2]

theorem sqrt_defect (c w : Sph 3) :
    joinDefect c w ≤ Real.sqrt 2 * Real.sqrt (joinDefect c w) ∧
    Real.sqrt (joinDefect c w) ≤ Real.sqrt 2 := by
  have h := defect_bounds c w
  have h2 : Real.sqrt (joinDefect c w) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h.2
  refine ⟨?_, h2⟩
  have := Real.mul_self_sqrt h.1
  nlinarith [Real.sqrt_nonneg (joinDefect c w)]

/-- Drift premise of the weighted potential for an arbitrary cutoff whose cost vanishes off Q. -/
theorem drift_summed (hv : JoinBondVariation.Stmt) {p : ℕ} (Q : Finset (Site p p))
    (χ : Site p p → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (h0 : ∀ x ∉ Q, joinCutoffCost χ x = 0)
    (c : Sph 3) (v : Config (Site p p) 3) :
    (∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i,
      joinSecond (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
        (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ))) ≤
      ∑ x ∈ Q, joinCutoffCost χ x * Real.sqrt (joinDefect c (v x)) := by
  classical
  have hz : ∀ x ∉ Q, ∀ i, (χ x - χ (x + step p p i)) ^ 2 = 0 ∧
      (χ x - χ (x - step p p i)) ^ 2 = 0 := by
    intro x hx i
    have h := h0 x hx
    have hs : ∑ i : Fin 2, ((χ x - χ (x + step p p i)) ^ 2 +
        (χ x - χ (x - step p p i)) ^ 2) = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · have : 0 < 6 * Real.sqrt 2 := by positivity
        exact absurd h this.ne'
      · exact h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hs i (Finset.mem_univ i)
    constructor <;> nlinarith [sq_nonneg (χ x - χ (x + step p p i)),
      sq_nonneg (χ x - χ (x - step p p i))]
  let σ : Site p p → ℝ := fun x => joinDefect c (v x)
  have step1 : ∀ i : Fin 2, ∑ x ∈ bondsMeeting Q i,
      joinSecond (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
        (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ)) ≤
      ∑ x ∈ Q, 6 * ((χ x - χ (x + step p p i)) ^ 2 + (χ x - χ (x - step p p i)) ^ 2) * σ x := by
    intro i
    have a1 : ∑ x ∈ bondsMeeting Q i,
        joinSecond (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
          (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ)) ≤
        ∑ x ∈ bondsMeeting Q i, (6 * (χ x - χ (x + step p p i)) ^ 2 * σ x +
          6 * (χ x - χ (x + step p p i)) ^ 2 * σ (x + step p p i)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      refine (hv c (v x) (v (x + step p p i)) _ _ (hχ _) (hχ _)).2.1.trans ?_
      have : 0 ≤ (χ x ^ 2 + χ (x + step p p i) ^ 2) *
        joinBond (v x) (v (x + step p p i)) ^ 2 := by positivity
      simp only [σ]; linarith
    refine a1.trans ?_
    rw [Finset.sum_add_distrib]
    have a2 : ∑ x ∈ bondsMeeting Q i, 6 * (χ x - χ (x + step p p i)) ^ 2 * σ x =
        ∑ x ∈ Q, 6 * (χ x - χ (x + step p p i)) ^ 2 * σ x := by
      symm
      refine Finset.sum_subset (fun x hx => mem_bondsMeeting.2 (Or.inl hx)) fun x _ hx => ?_
      rw [(hz x hx i).1]; ring
    have a3 : ∑ x ∈ bondsMeeting Q i, 6 * (χ x - χ (x + step p p i)) ^ 2 * σ (x + step p p i) =
        ∑ y ∈ Q, 6 * (χ y - χ (y - step p p i)) ^ 2 * σ y := by
      have e : ∑ y ∈ Q, 6 * (χ y - χ (y - step p p i)) ^ 2 * σ y =
          ∑ x ∈ Q.image (fun x => x - step p p i),
            6 * (χ x - χ (x + step p p i)) ^ 2 * σ (x + step p p i) := by
        rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sub_add_cancel]; ring
      rw [e]; symm
      refine Finset.sum_subset (Finset.subset_union_right) fun x _ hx => ?_
      have hx' : x + step p p i ∉ Q := fun h => hx (Finset.mem_image.2 ⟨_, h, by simp⟩)
      have := (hz _ hx' i).2
      rw [add_sub_cancel_right] at this
      have e2 : (χ x - χ (x + step p p i)) ^ 2 = 0 := by rw [← this]; ring
      rw [e2]; ring
    rw [a2, a3, ← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun x _ => by ring)
  refine (Finset.sum_le_sum fun i _ => step1 i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, joinCutoffCost]
  have hs := (sqrt_defect c (v x)).1
  have hn : 0 ≤ ∑ i : Fin 2, ((χ x - χ (x + step p p i)) ^ 2 + (χ x - χ (x - step p p i)) ^ 2) :=
    Finset.sum_nonneg fun i _ => by positivity
  simp only [σ]
  nlinarith [mul_le_mul_of_nonneg_left hs hn]

end SigmaModel.JoinLatticeProof
