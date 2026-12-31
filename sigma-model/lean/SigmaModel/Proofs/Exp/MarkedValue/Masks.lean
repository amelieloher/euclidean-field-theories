module

public import SigmaModel.Proofs.Exp.MarkedValue.LocalTests
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Local mask equivalences for MarkedValue (L1237, L1566)
-/

public section

namespace SigmaModel.MarkedValue

open Classical Finset
open scoped Matrix

private theorem plane_norm_le (z : Lattice) :
    euclNorm z ≤ |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
  rw [euclNorm, Real.sqrt_le_iff]
  constructor
  · positivity
  · have h₀ := sq_abs (z 0 : ℝ)
    have h₁ := sq_abs (z 1 : ℝ)
    have h₂ := mul_nonneg (abs_nonneg (z 0 : ℝ)) (abs_nonneg (z 1 : ℝ))
    nlinarith

private theorem plane_mid_bound (a b : EdgeOf Lattice) :
    euclNorm (edgePlace a - edgePlace b) / 2 ≤
      bondDist (toPlane a.1, a.2) (toPlane b.1, b.2) := by
  refine (div_le_div_of_nonneg_right (plane_norm_le _) (by norm_num)).trans ?_
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  have h (k : Fin 2) : |((edgePlace (a, i) - edgePlace (b, j)) k : ℝ)| / 2 =
      |((a k - b k : ℤ) : ℝ) + ((if i = k then 1 else 0) - if j = k then 1 else 0) / 2| := by
    rw [← show |(2 : ℝ)| = 2 by norm_num, ← abs_div]
    congr 1
    simp only [edgePlace, Pi.sub_apply, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have hu (l : Fin 2) : (unitStep l k : ℝ) = if l = k then 1 else 0 := by
      by_cases h : l = k <;> simp [unitStep, h]
    rw [hu i, hu j]
    ring
  rw [add_div, h 0, h 1]
  rfl

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
variable {𝕜 : Type} [RCLike 𝕜] {X : StepOn 𝕜 n G G'} {s : StepState n G G'}

private theorem extend_diff (T : Periods G) (q : Config G n) (f : Bond 0) :
    bondDiff (T.extend q) f = T.diff q (T.proj (toLattice f.1), f.2) := by
  unfold bondDiff Periods.extend Periods.diff Periods.tip Periods.step Bond.tip
  rw [LocSiteSums.toLattice_add, LocSiteSums.toLattice_step, map_add]

private theorem to_plane_inverse (x : Site 0 0) : toPlane (toLattice x) = x := by
  rcases x with ⟨x, y⟩
  rfl

private theorem mask_of_local (T : Periods G) (q : Config G n)
    {R u ρ : ℝ} (hR : 0 < R) (hu : 0 < u) (hs : R * Real.log (2 / u) ≤ ρ)
    (e : EdgeOf G)
    (hshort : ∀ f : EdgeOf Lattice, bondDist (T.liftBond e) (toPlane f.1, f.2) ≤ ρ →
      ‖T.diff q (T.projEdge f)‖ ≤ u) :
    T.mask R u q e = 1 := by
  unfold Periods.mask
  apply ite_eq_left
  intro f
  rw [extend_diff]
  by_cases hf : bondDist (T.liftBond e) f ≤ ρ
  · have h := hshort (toLattice f.1, f.2) (by simpa only [to_plane_inverse] using hf)
    refine h.trans ?_
    have hnon : 0 ≤ bondDist (T.liftBond e) f := by unfold bondDist; positivity
    exact le_mul_of_one_le_right hu.le (Real.one_le_exp (div_nonneg hnon hR.le))
  · have hh : Real.log (2 / u) ≤ bondDist (T.liftBond e) f / R :=
      (le_div_iff₀ hR).mpr (by nlinarith)
    have hnorm : ‖T.diff q (T.proj (toLattice f.1), f.2)‖ ≤ 2 := by
      unfold Periods.diff
      exact (norm_sub_le _ _).trans (by norm_num)
    calc
      _ ≤ 2 := hnorm
      _ = u * Real.exp (Real.log (2 / u)) := by
        rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hu.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hu.le

theorem fine_mask (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hs : X.S.rStar * Real.log (2 / X.u) ≤ X.M) (hp : X.IsPlaced s)
    {A : G' → Option Lattice} (ht : X.IsMarked s A) {e : EdgeOf G}
    (hn : X.Near s.m 5 (X.T.bondPlace e)) (hf : ¬ X.Near s.m (5 / 2) (X.T.bondPlace e)) :
    X.T.mask X.S.rStar X.u s.q e = 1 := by
  apply mask_of_local X.T s.q hR hu hs e
  intro f h
  have hd : X.T.placeDist (X.T.bondPlace (X.T.projEdge f)) (X.T.bondPlace e) ≤ X.M := by
    rw [Periods.projEdge, bond_proj_place]
    refine (place_bound_zero X.T _ _).trans ?_
    rw [show edgePlace f - X.T.bondPlace e = -(edgePlace (X.T.lift e.1, e.2) -
      edgePlace f) by rw [Periods.bondPlace, neg_sub], ObsTorus.euclNorm_neg]
    exact (plane_mid_bound (X.T.lift e.1, e.2) f).trans h
  have hn' : X.Near s.m 14 (X.T.bondPlace (X.T.projEdge f)) :=
    near_transfer hn (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
  have hm : Sum.inl (X.T.projEdge f) ∉ s.m := by
    intro h
    apply hf
    have ht' : X.Near s.m 0 (X.T.bondPlace (X.T.projEdge f)) := mark_near X s _ h 0 le_rfl
    rw [place_symm] at hd
    exact near_transfer ht' (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
  exact (ht.fine' _ (fine_in_region hg hc hM hp hn') hm hn').trans (by linarith)

private theorem coarse_mid_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (e : EdgeOf G') (f : EdgeOf Lattice) :
    X.T.placeDist (X.g.coarsePlace (X.T'.lift (X.T'.proj f.1), f.2))
      (X.g.coarsePlace (X.T'.lift e.1, e.2)) ≤
        X.g.side * bondDist (X.T'.liftBond e) (toPlane f.1, f.2) := by
  rw [coarse_proj_place hc]
  refine (place_bound_zero X.T _ _).trans ?_
  have h : X.g.coarsePlace f - X.g.coarsePlace (X.T'.lift e.1, e.2) =
      X.g.mat *ᵥ (edgePlace f - edgePlace (X.T'.lift e.1, e.2)) := by
    rw [Matrix.mulVec_sub]
    ext j
    simp [StepGrid.coarsePlace]
  rw [h, ObsTorus.norm_mat hg, show edgePlace f - edgePlace (X.T'.lift e.1, e.2) =
    -(edgePlace (X.T'.lift e.1, e.2) - edgePlace f) by rw [neg_sub], ObsTorus.euclNorm_neg,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (plane_mid_bound (X.T'.lift e.1, e.2) f) (Nat.cast_nonneg _)

theorem output_mask (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hR : 0 < X.S.rStar) (hu' : 0 < X.u')
    (hs : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side)
    {A : G' → Option Lattice} (ht : X.IsMarked s A) (ho : hasOutput s.m)
    (hp : X.IsPlaced s) {e : EdgeOf G'}
    (hn : X.Near s.m 6 (X.g.coarsePlace (X.T'.lift e.1, e.2)))
    (hf : ¬ X.Near s.m 2 (X.g.coarsePlace (X.T'.lift e.1, e.2))) :
    X.T'.mask X.S.rStar X.u' s.V e = 1 := by
  apply mask_of_local X.T' s.V hR hu' hs e
  intro f h
  let p := X.T'.projEdge f
  have hside : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hd : X.T.placeDist (X.g.coarsePlace (X.T'.lift p.1, p.2))
      (X.g.coarsePlace (X.T'.lift e.1, e.2)) ≤ X.M := by
    refine (coarse_mid_bound hg hc e f).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hside).mp h
  have hn' : X.Near s.m 14 (X.g.coarsePlace (X.T'.lift p.1, p.2)) :=
    near_transfer hn (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
  have hm : Sum.inr (Sum.inr p) ∉ s.m := by
    intro h
    apply hf
    have ht' : X.Near s.m 0 (X.g.coarsePlace (X.T'.lift p.1, p.2)) :=
      mark_near X s _ h 0 le_rfl
    rw [place_symm] at hd
    exact near_transfer ht' (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
  obtain ⟨k, hk, hh⟩ := hn'
  have hp' := coarse_in_support hg hc hM hh
  have hreg : p ∈ X.T'.bondsIn s.B :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hp k hk (mem_product.mp (mem_filter.mp hp').1).1,
      mem_univ _⟩, hp k hk (mem_filter.mp hp').2⟩
  have htest := ht.output p hreg ⟨k, hk, hh⟩
  rw [ite_eq_left ho] at htest
  exact not_lt.mp (fun h => hm (htest.mpr h))

private theorem fold_support {U U' V V' : Type} {l : U' → U} {p : V → V'} {K : U → V → ℝ}
    {u : U'} {v : V'} (h : foldKernel l p K u v ≠ 0) :
    ∃ z, p z = v ∧ K (l u) z ≠ 0 := by
  by_contra! hn
  apply h
  unfold foldKernel
  rw [← tsum_zero (L := SummationFilter.unconditional {z : V // p z = v})]
  exact tsum_congr fun z => hn z z.property

theorem isoM_near (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} {r : RowOf G'}
    (hn : X.ker.isoM h r ≠ 0) :
    X.T.placeDist (X.g.coarsePlace (X.T'.lift r.2.1, r.2.2)) (rowPos X h) ≤ cutRange X.M := by
  obtain ⟨z, hz, hne⟩ := fold_support hn
  rcases z with ⟨i, Y, j⟩
  have hy : X.T'.proj Y = r.2.1 := congrArg (fun r : RowOf G' => r.2.1) hz
  have hj : j = r.2.2 := congrArg (fun r : RowOf G' => r.2.2) hz
  change (X.O.cut X.g (cutRange X.M)).isoM _ (i, Y, j) ≠ 0 at hne
  have hb : placeDist (rowPos X h) (X.g.coarsePlace (Y, j)) ≤ cutRange X.M := by
    cases h with
    | inl x =>
      by_contra! hh
      apply hne
      exact ite_eq_right (not_le.mpr hh)
    | inr x =>
      by_contra! hh
      apply hne
      exact ite_eq_right (not_le.mpr hh)
  rw [← hy, ← hj, coarse_proj_place hc, place_symm]
  exact (place_bound_zero X.T _ _).trans hb

end SigmaModel.MarkedValue
