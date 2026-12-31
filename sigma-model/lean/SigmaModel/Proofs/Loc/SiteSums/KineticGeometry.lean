module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Loc.SiteSums.Geometry
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Locality of the kinetic masks and the count of nearby bonds (L2890). -/

public section

namespace SigmaModel.LocSiteSums

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem midpoint_lower (e f : Bond 0) :
    (stepNorm (toLattice f.1 - toLattice e.1) : ℝ) ≤ bondDist e f + 1 := by
  obtain ⟨⟨e₁, e₂⟩, μ⟩ := e
  obtain ⟨⟨f₁, f₂⟩, ν⟩ := f
  let a := ((coordInt e₁ - coordInt f₁ : ℤ) : ℝ)
  let b := ((coordInt e₂ - coordInt f₂ : ℤ) : ℝ)
  have hnorm : (stepNorm (toLattice (f₁, f₂) - toLattice (e₁, e₂)) : ℝ) = |a| + |b| := by
    change (((coordInt f₁ - coordInt e₁).natAbs + (coordInt f₂ - coordInt e₂).natAbs : ℕ) : ℝ) = _
    dsimp only [a, b]
    rw [← neg_sub (coordInt f₁) (coordInt e₁), ← neg_sub (coordInt f₂) (coordInt e₂)]
    simp [abs_sub_comm]
  rw [hnorm]
  have h (s t : ℝ) : |s| ≤ |s + t| + |t| := by
    simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (s + t) (-t)
  change |a| + |b| ≤ |a + ((if μ = 0 then 1 else 0) - if ν = 0 then 1 else 0) / 2| +
    |b + ((if μ = 1 then 1 else 0) - if ν = 1 then 1 else 0) / 2| + 1
  fin_cases μ <;> fin_cases ν <;> norm_num <;>
    linarith [h a (1 / 2), h a (-1 / 2), h b (1 / 2), h b (-1 / 2)]

theorem graphDist_tip_le (e : EdgeOf G) : T.graphDist e.1 (T.tip e) ≤ 1 := by
  have h : T.proj (unitStep e.2) = T.tip e - e.1 := by simp [Periods.tip, Periods.step]
  have hn (j : Fin 2) : stepNorm (unitStep j) = 1 := by fin_cases j <;> decide
  exact (graphDist_le_of_proj T h).trans_eq (hn e.2)

@[expose] noncomputable def kineticRadius (R b : ℝ) : ℕ := ⌈(4 * R + 2) * b⌉₊

theorem kineticRadius_pos {R b : ℝ} (hR : 0 < R) (hb : 1 ≤ b) :
    1 ≤ kineticRadius R b := by
  apply Nat.succ_le_iff.mpr
  exact Nat.lt_ceil.mpr (by push_cast; positivity)

theorem mask_eq_of_far {n : ℕ} {R b u : ℝ}
    (hR : 0 < R) (hb : 1 ≤ b) (hu : (2 * b)⁻¹ ≤ u) {x : G} {q q' : Config G n}
    (hq : Set.EqOn q q' ({x} : Set G)ᶜ) (e : EdgeOf G)
    (he : kineticRadius R b < T.graphDist e.1 x) :
    T.mask R u q e = T.mask R u q' e := by
  classical
  unfold Periods.mask
  congr 1
  apply propext
  apply forall_congr'
  intro f
  let D := bondDist (T.liftBond e) f
  by_cases hd : 4 * b * R ≤ D
  · have hb₀ : 0 < 2 * b := by positivity
    have hD : 4 * b ≤ D / R := (le_div_iff₀ hR).mpr hd
    have hExp := Real.add_one_le_exp (D / R)
    have hU : 2 ≤ u * Real.exp (D / R) := by
      have hm := (inv_le_iff_one_le_mul₀ hb₀).mp hu
      have hnn : 0 ≤ u := (inv_nonneg.mpr hb₀.le).trans hu
      have h4 : 4 * b ≤ Real.exp (D / R) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hnn]
    exact iff_of_true ((plane_chord_le_two _ _).trans hU) ((plane_chord_le_two _ _).trans hU)
  · let y := T.proj (toLattice f.1)
    have hl : T.proj (toLattice (T.liftBond e).1) = e.1 := by
      simp only [Periods.liftBond, toLattice_toPlane, T.proj_lift]
    have hproj : T.proj (toLattice f.1 - toLattice (T.liftBond e).1) = y - e.1 := by
      rw [map_sub, hl]
    have hhead : (T.graphDist e.1 y : ℝ) ≤ D + 1 := by
      exact (Nat.cast_le.mpr (graphDist_le_of_proj T hproj)).trans (midpoint_lower _ _)
    have htip : (T.graphDist e.1 (T.proj (toLattice f.tip)) : ℝ) ≤ D + 2 := by
      rw [planeTip_proj]
      have htri := graphDist_triangle T e.1 y (y + T.step f.2)
      have ht : T.graphDist y (y + T.step f.2) ≤ 1 := graphDist_tip_le T (y, f.2)
      have ht' : (T.graphDist e.1 (y + T.step f.2) : ℝ) ≤ T.graphDist e.1 y + 1 := by
        exact_mod_cast htri.trans (Nat.add_le_add_left ht _)
      linarith
    have hbound : D + 2 ≤ (kineticRadius R b : ℝ) := by
      have hceil := Nat.le_ceil ((4 * R + 2) * b)
      change (4 * R + 2) * b ≤ (kineticRadius R b : ℝ) at hceil
      linarith [lt_of_not_ge hd]
    have hne (z : G) (hz : (T.graphDist e.1 z : ℝ) ≤ D + 2) : z ≠ x := by
      intro h
      subst z
      exact (not_le_of_gt he) (Nat.cast_le.mp (hz.trans hbound))
    rw [bondDiff_eq_of_ne T hq _ (hne y (by linarith)) (hne _ htip)]

open Classical in
theorem nearby_edges_card [Fintype G] (x : G) (r : ℕ) :
    (Finset.univ.filter fun e : EdgeOf G => T.graphDist e.1 x ≤ r).card ≤ 2 * (2 * r + 1) ^ 2 := by
  have h : (Finset.univ.filter fun e : EdgeOf G => T.graphDist e.1 x ≤ r) =
      (Finset.univ.filter fun y => T.graphDist x y ≤ r) ×ˢ (Finset.univ : Finset (Fin 2)) := by
    ext e
    simp [graphDist_comm T e.1 x]
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm _ 2]
  exact Nat.mul_le_mul_left 2 (graphBall_card T x r)

end SigmaModel.LocSiteSums
