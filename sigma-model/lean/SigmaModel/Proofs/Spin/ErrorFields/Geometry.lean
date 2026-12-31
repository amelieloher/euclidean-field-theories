module

public import SigmaModel.Proofs.Spin.Auxiliary.Windows
public import SigmaModel.Proofs.Spin.Contraction.WindowRows
public import SigmaModel.Proofs.Obs.Energy.Geometry
public import SigmaModel.Proofs.Obs.TorusStep.Grid

/-!
# Comparing radial distances before and after the auxiliary lift (L3586–L3591).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open SpinContraction DriftHighPrediction ObsTorus
open scoped Matrix

theorem inputLift_project {L r : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (_hg : (ordinaryGrid φ L).IsLawful) (o : Lattice) (x : (spinAux L r).Grp 0) :
    inputLabel (ordinaryGrid φ L) o
      (SpinAuxiliary.inputLift (ordinaryGrid φ L) ((ordinaryGrid φ L).index o) x) = x := by
  let g := ordinaryGrid φ L
  let P := (spinAux L r).per 0
  let Q := (spinAux L r).per 1
  let v := P.lift x
  let Y := g.index v
  let u := Q.lift (Q.proj Y)
  have hz : Q.proj (u - Y) = 0 := by simp [u, Q.proj_lift]
  have hp : P.proj (g.mat *ᵥ (u - Y)) = 0 :=
    (auxiliary_coarse φ L r _).mpr ⟨u-Y,hz,rfl⟩
  change P.proj (g.mat *ᵥ (g.index o + u) + (v - g.mat *ᵥ Y) -
    g.mat *ᵥ g.index o) = x
  rw [Matrix.mulVec_add, show g.mat *ᵥ g.index o + g.mat *ᵥ u + (v - g.mat *ᵥ Y) -
    g.mat *ᵥ g.index o = v + (g.mat *ᵥ u - g.mat *ᵥ Y) by abel,
    ← Matrix.mulVec_sub, map_add, hp, P.proj_lift, add_zero]

theorem inputLift_radial {L r : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (hg : (ordinaryGrid φ L).IsLawful) (o : Lattice) (x : (spinAux L r).Grp 0) :
    euclNorm (SpinAuxiliary.inputLift (ordinaryGrid φ L)
      ((ordinaryGrid φ L).index o) x - o) ≤
      8 * L + 4 * ((spinAux L r).per 0).dist (inputLabel (ordinaryGrid φ L) o o) x := by
  let g := ordinaryGrid φ L
  let P := (spinAux L r).per 0
  let Q := (spinAux L r).per 1
  let v := P.lift x
  let Y := g.index v
  let u := Q.lift (Q.proj Y)
  let O := g.index o
  have hidx (a : Lattice) : g.index (a - g.mat *ᵥ g.index a) = 0 := by
    have h := hg.index_add (a - g.mat *ᵥ g.index a) (g.index a)
    rw [sub_add_cancel] at h
    exact add_right_cancel (by simpa only [zero_add] using h.symm)
  have hv := ObsEnergy.block_diameter hg (hidx v)
  have ho := ObsEnergy.block_diameter hg (hidx o)
  have hdist := blockOf_dist hg (auxiliary_coarse φ L r) (inputLabel g o o) x
  rw [inputLabel_block hg] at hdist
  have he : P.blockOf g Q x = Q.proj Y := rfl
  rw [he, aux_output_dist] at hdist
  have hmat : euclNorm (g.mat *ᵥ u) = L * euclNorm u := norm_mat hg _
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  change euclNorm (g.mat *ᵥ (O+u) + (v-g.mat *ᵥ Y) - o) ≤ _
  rw [Matrix.mulVec_add, show g.mat *ᵥ O + g.mat *ᵥ u + (v - g.mat *ᵥ Y) - o =
    g.mat *ᵥ u + ((v-g.mat *ᵥ Y) - (o-g.mat *ᵥ O)) by abel]
  refine (euclNorm_add_le _ _).trans ?_
  rw [hmat]
  have hz := euclNorm_add_le (v-g.mat *ᵥ Y) (-(o-g.mat *ᵥ O))
  rw [euclNorm_neg, ← sub_eq_add_neg] at hz
  change euclNorm (v-g.mat *ᵥ Y) ≤ 2 * L at hv
  change euclNorm (o-g.mat *ᵥ O) ≤ 2 * L at ho
  change euclNorm u ≤ 4 * (1 + P.dist (inputLabel g o o) x / (L : ℝ)) at hdist
  have hmul' := mul_le_mul_of_nonneg_left hdist hL.le
  have heq : (L : ℝ) * (4*(1 + P.dist (inputLabel g o o) x / L)) =
      4*L + 4*P.dist (inputLabel g o o) x := by field_simp
  rw [heq] at hmul'
  change _ ≤ 8*L + 4*P.dist (inputLabel g o o) x
  linarith

/-- The actual period is long once both rectangular sides are long. -/
theorem rectangle_long (t w : ℕ) [NeZero t] [NeZero w] (a : ℝ)
    (ht : a ≤ t) (hw : a ≤ w) : (Periods.square t w).Long a := by
  intro z hz hp
  have h₁ : (z 0 : ZMod t) = 0 := congrArg Prod.fst hp
  have h₂ : (z 1 : ZMod w) = 0 := congrArg Prod.snd hp
  have he : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! h
    apply hz
    funext i
    fin_cases i <;> simp [h]
  rcases he with hh | hh
  · obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h₁
    have hk₀ : k ≠ 0 := by intro H; simp [H] at hk; exact hh hk
    have H : (t : ℤ) ≤ |z 0| := by
      rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs hk₀)
    exact ht.trans ((by exact_mod_cast H : (t:ℝ) ≤ |(z 0 : ℝ)|).trans (ObsTorus.coord_abs_le z 0))
  · obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h₂
    have hk₀ : k ≠ 0 := by intro H; simp [H] at hk; exact hh hk
    have H : (w : ℤ) ≤ |z 1| := by
      rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs hk₀)
    exact hw.trans ((by exact_mod_cast H : (w:ℝ) ≤ |(z 1 : ℝ)|).trans (ObsTorus.coord_abs_le z 1))

theorem margin_side_bound {L N i j t w : ℕ} [NeZero L] [NeZero t] [NeZero w]
    (hi : i ≤ j) (B P : ℝ)
    (hm : LocMargin L N i (towerSide L t j 0) (towerSide L w j 0) B P) :
    B^P ≤ towerSide L t j i ∧ B^P ≤ towerSide L w j i := by
  obtain ⟨u,hu,_,ht,hw,hpow⟩ := hm
  have ht' : L^i * towerSide L t j i = towerSide L t j 0 := by
    simp only [towerSide, Nat.sub_zero, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  have hw' : L^i * towerSide L w j i = towerSide L w j 0 := by
    simp only [towerSide, Nat.sub_zero, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  have hpower : L^u = L^i * L^(u-i) := by rw [← pow_add, Nat.add_sub_of_le hu.le]
  rw [← ht',hpower] at ht
  rw [← hw',hpower] at hw
  have hLi : 0 < L^i := pow_pos (NeZero.pos L) _
  have ht'' := (Nat.dvd_of_mul_dvd_mul_left hLi ht)
  have hw'' := (Nat.dvd_of_mul_dvd_mul_left hLi hw)
  have hT : 0 < towerSide L t j i := NeZero.pos _
  have hW : 0 < towerSide L w j i := NeZero.pos _
  refine ⟨hpow.trans ?_,hpow.trans ?_⟩
  · exact_mod_cast Nat.le_of_dvd hT ht''
  · exact_mod_cast Nat.le_of_dvd hW hw''

/-- Auxiliary radial decay transfers to the actual period with a fixed-side constant. -/
theorem radial_decay {L r : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (hg : (ordinaryGrid φ L).IsLawful) {G : Type} [AddCommGroup G] (T : Periods G)
    (o : Lattice) (y : (spinAux L r).Grp 0) :
    spinDecay (((spinAux L r).per 0).dist y (inputLabel (ordinaryGrid φ L) o o)) ≤
      (5+8*(L:ℝ))^10 * spinDecay (T.dist
        (T.proj (SpinAuxiliary.inputLift (ordinaryGrid φ L) ((ordinaryGrid φ L).index o) y))
        (T.proj o)) := by
  let g := ordinaryGrid φ L
  let d := ((spinAux L r).per 0).dist y (inputLabel g o o)
  let z := SpinAuxiliary.inputLift g (g.index o) y
  have h := (ObsTorus.dist_sub_le T z o).trans (inputLift_radial hg o y)
  rw [DriftHighPrediction.dist_symm _ (inputLabel g o o)] at h
  have hd : 0 ≤ d := DriftHighPrediction.dist_nonneg _ _ _
  have hz : 0 ≤ T.dist (T.proj z) (T.proj o) := DriftHighPrediction.dist_nonneg _ _ _
  change spinDecay d ≤ _
  unfold spinDecay
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (1+d)^10)
    (by positivity : 0 < (1+T.dist (T.proj z) (T.proj o))^10)).mpr
  rw [one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hd
    change 1 + T.dist (T.proj z) (T.proj o) ≤ (5+8*(L:ℝ))*(1+d)
    nlinarith) _

end SigmaModel.SpinErrorFieldsBounds
