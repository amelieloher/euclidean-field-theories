module

public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Pair

/-! # Assigning mixed labels to a precision pair in RegularPotentialDifference (P2:L2683–2687). -/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.RegularPotentialDifference

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

theorem pair_localized (T₀ T₁ : Endpoint D) {C r q K : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hqr : q ≤ r) (hK : 1 ≤ K)
    (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ ≤ 1)
    (hcut : ∀ b (u : Amb d), ∀ j, 1 ≤ j → j ≤ 7 → ∀ v : Fin j → Amb d, (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ j (coord D.trunc D.tests.τ b) u v‖ ≤
        K * (if D.tests.τ/32 ≤ ‖u‖ then D.tests.τ⁻¹ else 1)^j)
    (hfr : ∀ x : g.X,
      let R := changedDist T₀.V T₁.V (g.index x)
      (0 < R → ∀ u : Amb d, ‖T₁.E x u - T₀.E x u‖ ≤ C * D.tests.τ * Real.exp (-r*R) * ‖u‖) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ∀ (J : Fin j → g.Y) (w : Fin j → Amb (d+1)),
        (∀ i, ‖w i‖ ≤ 1) → ∀ u : Amb d, ‖u‖ ≤ 1 →
        let s := ∑ i, (siteDist (g.index x) (J i) : ℝ)
        ‖jet (fun W => D.localFrame T₁.V T₁.E W x u) T₁.V J w‖ ≤ C * Real.exp (-r*s) ∧
        ‖jet (fun W => D.localFrame T₁.V T₁.E W x u) T₁.V J w -
          jet (fun W => D.localFrame T₀.V T₀.E W x u) T₀.V J w‖ ≤ C * Real.exp (-r * (R + s)))
    (z : EuclidCoords g.X d) {m : ℕ} (hm : m ≤ 7)
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1))
    (hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1)
    (b : Bool) (x y : g.X) :
    let J := blockLabel g ∘ I
    let s := ∑ j, min (siteDist (J j) (g.index x) : ℝ) (siteDist (J j) (g.index y) : ℝ)
    let t := min (changedDist T₀.V T₁.V (g.index x)) (changedDist T₀.V T₁.V (g.index y))
    |iteratedFDeriv ℝ m (pairDot T₁ b z x y - pairDot T₀ b z x y) 0
        (fun i => direction (I i) (v i))| ≤
      (2*128^3*(2*(1+C))^2*K^2) * ((1 + ‖euclidSite z x‖) * (1 + ‖euclidSite z y‖)) *
        (∏ j, coordScale D.tests.τ z (I j)) * Real.exp (-q*s-r*t) := by
  intro J s t
  let near := fun j => min (siteDist (J j) (g.index x) : ℝ) (siteDist (J j) (g.index y) : ℝ)
  let w := fun j => coordScale D.tests.τ z (I j) * Real.exp (-q*near j)
  let U := fun j => direction (I j) (v j)
  let R := fun x : g.X => Real.exp (-r * changedDist T₀.V T₁.V (g.index x))
  let A := fun x : g.X => K * (1+‖euclidSite z x‖)
  have hsc (j : Fin m) := one_le_coordScale hτ hτ₁ z (I j)
  have hw (j : Fin m) : 0 ≤ w j := mul_nonneg (zero_le_one.trans (hsc j)) (Real.exp_nonneg _)
  have hR (x : g.X) : 0 ≤ R x := Real.exp_nonneg _
  have hA (x : g.X) : 0 ≤ A x := by dsimp only [A]; positivity
  have hn (a : Bool) (j : Fin m) :
      near j ≤ (siteDist (J j) (g.index (if a then y else x)) : ℝ) := by
    cases a
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hwf (a : Bool) (i : Fin m) (Y : g.Y) (hi : I i = .inr Y) :
      Real.exp (-r * siteDist (g.index (if a then y else x)) Y) ≤ w i := by
    have hJ : J i = Y := by simp only [J, Function.comp_apply, hi, blockLabel, Sum.elim_inr, id_eq]
    have hd := hn a i
    rw [hJ, Bg.PathGeometry.dist_comm Y] at hd
    have hh := mul_le_mul hqr hd (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hq.trans hqr)
    apply (Real.exp_le_exp.mpr (by linarith)).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) (hsc i))
  have hwc (a : Bool) (i : Fin m) (hi : I i = .inl (if a then y else x)) :
      coordScale D.tests.τ z (I i) ≤ w i := by
    have hJ : J i = g.index (if a then y else x) := by
      simp only [J, Function.comp_apply, hi, blockLabel, Sum.elim_inl]
    have hd := hn a i
    rw [hJ, (Bg.PathGeometry.dist_zero_iff _ _).2 rfl, Nat.cast_zero] at hd
    have he : near i = 0 := hd.antisymm (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    simp only [w, he, mul_zero, Real.exp_zero, mul_one, le_refl]
  have h := pairDot_delta hm T₀ T₁ hτ b z x y U w hw (F := 2*(1+C))
    (X := A x) (Y := A y) (R := R x) (S := R y)
    (by positivity) (hA x) (hA y) (hR x) (hR y) ?_ ?_ id
  · have hRy : R x + R y ≤ 2 * Real.exp (-r*t) := by
      have hl (z : g.X) (hz : t ≤ changedDist T₀.V T₁.V (g.index z)) :
          R z ≤ Real.exp (-r*t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr (hq.trans hqr)))
      linarith [hl x (min_le_left _ _), hl y (min_le_right _ _)]
    change |iteratedFDeriv ℝ m (pairDot T₁ b z x y - pairDot T₀ b z x y) 0 (U ∘ id)| ≤ _
    refine h.trans ?_
    calc
      _ ≤ (128^3 * (2*(1+C))^2 * A x * A y * (2 * Real.exp (-r*t))) * ∏ j, w j := by
        have hp : 0 ≤ ∏ j, w j := Finset.prod_nonneg fun j _ => hw j
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRy (by positivity)) hp
      _ = _ := by
        rw [show -q*s-r*t = -q*s + -r*t by ring, Real.exp_add]
        simp only [w, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, A, s, near]
        ring
  · intro a
    dsimp only
    intro j hj σ
    let x' := if a then y else x
    have h := shiftedFrame_bounds T₀ T₁ hC (hq.trans hqr) hτ₁ x' (hfr x').1 (hfr x').2
      (hj.trans hm) I v (fun i => (hv i).2) σ hw (hwf a)
    refine ⟨fun T hT => ?_, ?_⟩
    · rcases hT with hT | hT
      · subst T
        exact h.1.1
      · have he : T = T₁ := hT
        subst T
        exact h.1.2
    · have he : (if a then R y else R x) = R x' := by cases a <;> rfl
      rw [he, mul_right_comm]
      exact h.2
  · intro a
    dsimp only
    intro j hj σ
    have h := localCoord_jet hK hτ hcut b z (if a then y else x) (hj.trans hm)
      I v (fun i => (hv i).1) σ hw (hwc a)
    cases a <;> exact h

end
end SigmaModel.RegularPotentialDifference
