module

public import SigmaModel.Proofs.Exp.BondTerms.MeanLocal
public import SigmaModel.Proofs.Exp.BondTerms.FoldedBounds
public import SigmaModel.Proofs.Exp.BondTerms.LinearJets

/-!
# Fourth-order normalized-mean contraction (L1412–L1416)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (f : X.T'.bondsIn s.B)

@[expose] def meanChordBudget : ℝ := (80 + 6 * X.Kc) * (1 + X.M) * X.u

@[expose] def meanBudget (R Kc : ℝ) : ℝ :=
  R * (1 + R) * 4000000 * (80 + 6 * Kc) ^ 2 * (3 * Kc) ^ 2

private theorem inner_diff_identity (p q w : Amb n) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hw : ‖w‖ = 1) :
    inner ℝ (p - q) w =
      (inner ℝ (q - w) (q - w) - inner ℝ (p - w) (p - w)) / 2 := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, norm_sub_sq_real, hp, hq, hw]
  ring

variable (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) {a : Lattice} {o : G'}
    (ha : X.T'.proj a = o) (hf : NearBase X a 0 (X.g.mat *ᵥ (liftBond X s f).1))
    (hfar : ¬ X.Near s.m 5 (X.g.coarsePlace (liftBond X s f)))
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hK : 0 ≤ X.Kc) (hu : 0 < X.u') (hu' : X.u' ≤ 2 * X.u) (hsmall : 8 * X.u' ≤ 1)

variable {m : ℕ} (hm : m ≤ 8) (A : Fin m → G' → Skew n)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)

include hg hc hM ha hf hfar hgood hK hu hu' hsmall hm hA in
theorem mean_chord_jet (w : Amb n) (_hw : ‖w‖ = 1)
    (hw' : ‖w - (s.V o : Amb n)‖ ≤ (32 * (1 + X.M) + 6 * X.Kc) * X.u)
    (Y : Lattice) {k : ℕ} (hY : NearBase X a k (X.g.mat *ᵥ Y)) (hk : k ≤ 3) :
    Jet8 (fun z => (rotateSpins A z s.V (X.T'.proj Y) : Amb n) - w) (meanChordBudget X) := by
  have hparent := parent_chord X s f hg hc hM ha hf hfar hgood hu.le hu' Y hY hk
  have hdisp : ‖(s.V (X.T'.proj Y) : Amb n) - w‖ ≤
      32 * (1 + X.M) * X.u + (32 * (1 + X.M) + 6 * X.Kc) * X.u := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (s.V o : Amb n) _).trans ?_
    rw [norm_sub_rev (s.V o : Amb n) w]
    exact add_le_add hparent hw'
  have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
  have hmt := mul_le_mul_of_nonneg_right hm' hu.le
  have h := rotation_near A s.V (X.T'.proj Y) w (by positivity : 0 < 8 * X.u')
    hsmall hmt hu.le (fun j v => hA j _ v)
  apply h.mono
  unfold meanChordBudget
  have hu₀ : 0 ≤ X.u := by linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hu₀,
    mul_nonneg (mul_nonneg hK (Nat.cast_nonneg (α := ℝ) X.M)) hu₀]
  -- Only the direction of the normalized mean enters this estimate.

include hg hc hM ha hf hfar hgood hK hu hu' hsmall hm hA in
theorem mean_diff_jet (w : Amb n) (hw : ‖w‖ = 1)
    (hw' : ‖w - (s.V o : Amb n)‖ ≤ (32 * (1 + X.M) + 6 * X.Kc) * X.u)
    (e : EdgeOf Lattice) {k : ℕ} (he : NearBase X a k (X.g.mat *ᵥ e.1)) (hk : k ≤ 2) :
    Jet8 (fun z => inner ℝ (X.T'.diff (rotateSpins A z s.V) (projEdge X e)) w)
      (4000000 * (meanChordBudget X) ^ 2) := by
  have hdist : euclNorm (X.g.mat *ᵥ (e.1 + unitStep e.2) - X.g.mat *ᵥ e.1) ≤ hop X := by
    rw [Matrix.mulVec_add, add_sub_cancel_left, norm_mat hg, norm_unit, mul_one]
    unfold hop
    linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M), Nat.cast_nonneg (α := ℝ) X.g.side]
  have hb := mean_chord_jet X s f hg hc hM ha hf hfar hgood hK hu hu' hsmall hm A hA
    w hw hw' e.1 he (by omega)
  have ht := mean_chord_jet X s f hg hc hM ha hf hfar hgood hK hu hu' hsmall hm A hA
    w hw hw' (e.1 + unitStep e.2) (he.step X hdist) (by omega)
  have hj := ((hb.inner hb).sub (ht.inner ht)).smul (1 / 2)
  convert hj using 1
  · funext z
    change inner ℝ ((rotateSpins A z s.V (X.T'.tip (projEdge X e)) : Amb n) -
      rotateSpins A z s.V (projEdge X e).1) w = _
    rw [show X.T'.tip (projEdge X e) = X.T'.proj (e.1 + unitStep e.2) by
      simp [projEdge, Periods.tip, Periods.step]]
    exact (inner_diff_identity _ _ w (by simp) (by simp) hw).trans (by
      simp [projEdge, smul_eq_mul, div_eq_mul_inv, mul_comm])
  · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring

include hg hc hM ha hf hfar hgood hK hu hu' hsmall hm hA in
theorem mean_coarse_jet {R : ℝ} {ε : EdgeCoef} (hR : 0 ≤ R)
    (hRoot : X.O.root' = edgeKer ε) (hc₀ : X.S.c₀ ≤ 1)
    (hrow : RowLe X.ker.root' R)
    (w : Amb n) (hw : ‖w‖ = 1)
    (hw' : ‖w - (s.V o : Amb n)‖ ≤ (32 * (1 + X.M) + 6 * X.Kc) * X.u)
    (i : Fin 2) :
    Jet8 (fun z => inner ℝ (coarseD X s.B (fun Y => (rotateSpins A z s.V Y : Amb n)) (i, f)) w)
      ((1 + R) * (4000000 * (meanChordBudget X) ^ 2)) := by
  let D := 4000000 * (meanChordBudget X) ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  by_cases hi : i = 0
  · have h := mean_diff_jet X s f hg hc hM ha hf hfar hgood hK hu hu' hsmall hm A hA
      w hw hw' (liftBond X s f) hf (by omega)
    simp only [liftBond_proj] at h
    have h' := h.smul √X.S.c₀
    have hle : √X.S.c₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hc₀
    have hle : |√X.S.c₀| * D ≤ (1 + R) * D := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by linarith) hD
    convert h'.mono hle using 1
    funext z
    simp [coarseD, hi, Periods.diff, real_inner_smul_left, smul_eq_mul]
  · have hterm (e : X.T'.bondsIn s.B) :
        Jet8 (fun z => X.ker.root' f.val e.val *
          inner ℝ (X.T'.diff (rotateSpins A z s.V) e.val) w) (|X.ker.root' f.val e.val| * D) := by
      by_cases he : X.ker.root' f.val e.val = 0
      · simpa [he] using (Jet8.const (E := Fin m → ℝ) (0 : ℝ))
      · obtain ⟨z, hz, hne⟩ := root'_lift_nonzero X hRoot (liftBond X s f) e.val
          (by rwa [liftBond_proj])
        have hnear := root'_near X hg (liftBond X s f) z hf hne
        have h := mean_diff_jet X s f hg hc hM ha hf hfar hgood hK hu hu' hsmall hm A hA
          w hw hw' z hnear (by omega)
        rw [hz] at h
        simpa only [smul_eq_mul] using h.smul (X.ker.root' f.val e.val)
    have hsum := Jet8.sum (S := Finset.univ) (fun e _ => hterm e)
    have hle : (∑ e : X.T'.bondsIn s.B, |X.ker.root' f.val e.val| * D) ≤ (1 + R) * D := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((sum_abs_bound hrow f.val Subtype.val
        (Subtype.val_injective (p := fun e => e ∈ X.T'.bondsIn s.B))).trans (by linarith)) hD
    convert hsum.mono hle using 1
    funext z
    simp [coarseD, hi, Periods.diff, sum_inner, real_inner_smul_left]

end SigmaModel.BondTerms
