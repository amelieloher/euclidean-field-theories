module

public import SigmaModel.Proofs.Screen.PairWedge.OnePair
public import SigmaModel.Proofs.Screen.PairWedge.Scaling

/-!
# ScreenPairWedge

The separated-rotation estimate of l.scr.pair/i, L5903–L5908 and L5917–L5970.
The internal-bond localization, conditional tensor estimate and trace telescope
give the estimate for every finite family of separated tile pairs.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc Bg ScreenPairWedge

theorem ScreenPairWedge.proof_of (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hdual : HodgeNormDual.Stmt) (hTwo : TwoRotations.Stmt)
    (hComplex : FormComplexify.Stmt) : ScreenPairWedge.Stmt := by
  classical
  intro n L hn hL K hK
  obtain ⟨C, hC, hlog⟩ := ScreenLogTelescope.proof L hL
  refine ⟨multiplierConstant ^ 2 * momentConstant n L K C,
    mul_pos (sq_pos_of_pos multiplierConstant_pos) (momentConstant_pos hn hK hC), ?_⟩
  intro β B J hscale t w k j hJ hj hbox a A A' hA hA' X r₀ ell T I d hI μ _ hμ M hM V
  let S : ScaleContext n L J k j t w K β B a μ :=
    ⟨hn, hL, hK, hscale, hJ, hj, hbox, hμ, hM⟩
  let F : TileFamily X ell T := tileFamily hbox a (pow_pos (by omega : 0 < L) _) (pow_dvd_pow L hj)
  let P := ↥I
  let e (p : P) : T × T := (⟨p.val.1, (hI p.val p.property).1⟩,
    ⟨p.val.2, (hI p.val p.property).2.1⟩)
  have he : Function.Injective e := fun p q h =>
    Subtype.ext (Prod.ext (congrArg (fun x : T × T => x.1.val) h)
      (congrArg (fun x : T × T => x.2.val) h))
  have hsep (p : P) : 10 * ell ≤ siteMaxDist (F.anchor (e p).1) (F.anchor (e p).2) :=
    (hI p.val p.property).2.2.2 _ (F.anchor_mem (e p).1) _ (F.anchor_mem (e p).2)
  let h : ℝ := (L : ℝ) ^ min J j
  have hβ := S.beta_pos
  have hell : 0 < ell := pow_pos (by omega : 0 < L) _
  have hh : 0 < h := by dsimp [h]; positivity
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hhr : h ≤ r₀ := by
    dsimp [h, r₀]
    push_cast
    exact pow_le_pow_right₀ hL' (min_le_left ..)
  have hhe : h ≤ ell := by
    dsimp [h, ell]
    push_cast
    exact pow_le_pow_right₀ hL' (min_le_right ..)
  let Y (p : P) := enlargement F (e p).1 ∪ enlargement F (e p).2
  let χ (p : P) := pairχ F (e p).1 (e p).2
  let U (p : P) := wedgeField p.val.1 p.val.2 (planeGen A.1 A.2) (planeGen A'.1 A'.2)
  let W (p : P) (q : Config (Site t w) n) (I' : Idx (Site t w) n 2) :=
    (d p.val : ℂ) * U p q I'
  have hY (p : P) : Y p ⊆ X := Finset.union_subset
    (enlargement_sub F (e p).1) (enlargement_sub F (e p).2)
  have hU (p : P) (I' : Idx (Site t w) n 2) : Continuous fun q => U p q I' :=
    wedge_continuous _ _ _ _ _
  have hf (p : P) (Z : Finset (Site t w)) (ξ : Config (Site t w) n) (q : Config Z n) :
      arr (boxArr Z (U p) ξ q) ∈ fibre ℂ q 2 :=
    wedge_fibre_complex _ _ _ _ (plane_skew A) (plane_skew A') Z ξ q
  have hW (p : P) (I' : Idx (Site t w) n 2) : Continuous fun q => W p q I' :=
    continuous_const.mul (hU p I')
  have hWf (p : P) (Z : Finset (Site t w)) (ξ : Config (Site t w) n) (q : Config Z n) :
      arr (boxArr Z (W p) ξ q) ∈ fibre ℂ q 2 := by
    rw [boxArr_smul]
    exact Submodule.smul_mem _ _ (hf p Z ξ q)
  have hWχ (p : P) (q : Config (Site t w) n) (I' : Idx (Site t w) n 2)
      (hp : W p q I' ≠ 0) : χ p (labels I') = 1 := by
    have hp' : U p q I' ≠ 0 := fun hz => hp (by simp [W, hz])
    exact pairχ_one F hell (e p).1 (e p).2 (cutoffs_disjoint F hell _ _ (hsep p)).1 _
      (wedge_support _ _ _ _ q I' hp')
  have hloc := localized_inverse (p := 1) hcut hrest hdual (by omega : 2 ≤ n)
    hβ hh hhr (by norm_num : (0 : ℝ) ≤ 4 * 225 ^ 2) X P Y hY χ
    (fun p => pairχ_symm F (e p).1 (e p).2)
    (fun p => pairχ_support F hell (e p).1 (e p).2)
    (pairχ_sq F hell e he) (fun x y hxy l => pairχ_diff F hell e he hxy l)
    W hW hWf hWχ μ hμ
  have hV : V = fun q I' => ∑ p : P, W p q I' := by
    funext q I'
    simp only [V, Complex.ofReal_sum, Complex.ofReal_mul, W, U, wedgeField_expansion]
    simpa only [Complex.ofReal_sum] using (Finset.sum_coe_sort I (fun p => (d p : ℂ) *
      (↑(∑ x ∈ p.1, ∑ y ∈ p.2,
        screenRotationWedge x y (planeGen A.1 A.2) (planeGen A'.1 A'.2) q I') : ℂ))).symm
  rw [hV]
  have hsum : 0 ≤ ∑ p : P, ∫ η, screenBoxInverse β h (Y p) (W p) η ∂μ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hloc' : (∫ η, screenBoxInverse β r₀ X (fun q I' => ∑ p : P, W p q I') η ∂μ) ≤
      multiplierConstant * ∑ p : P, ∫ η, screenBoxInverse β h (Y p) (W p) η ∂μ := by
    refine hloc.trans (mul_le_mul_of_nonneg_right ?_ hsum)
    simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) * 2 = 8 by norm_num] using
      multiplier_le hell hh hhe
  let b : ℝ := multiplierConstant * momentConstant n L K C * M.toReal *
    screenLog r₀ ell ^ 2 / β ^ 2
  have hterm (p : P) : (∫ η, screenBoxInverse β h (Y p) (W p) η ∂μ) ≤
      b * (d p.val ^ 2 * p.val.1.card * p.val.2.card) := by
    have heq (η : Config (Site t w) n) :
        screenBoxInverse β h (Y p) (W p) η =
          d p.val ^ 2 * screenBoxInverse β h (Y p) (U p) η :=
      inverse_smul β h (Y p) (d p.val) (U p) (hU p) (hf p) η
    simp_rw [heq, integral_const_mul]
    have ho := one_pair hcut hdual hTwo hComplex S (hlog J j) F
      (e p).1 (e p).2 (hsep p) A A' hA hA'
    refine (mul_le_mul_of_nonneg_left ho (sq_nonneg _)).trans_eq ?_
    dsimp [b, e, r₀, ell, M, X]
    push_cast
    ring
  calc
    _ ≤ multiplierConstant * ∑ p : P, ∫ η, screenBoxInverse β h (Y p) (W p) η ∂μ := hloc'
    _ ≤ multiplierConstant * ∑ p : P, b * (d p.val ^ 2 * p.val.1.card * p.val.2.card) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hterm p) multiplierConstant_pos.le
    _ = _ := by
      rw [← Finset.mul_sum]
      have he : ∑ p : P, d p.val ^ 2 * p.val.1.card * p.val.2.card =
          ∑ p ∈ I, d p ^ 2 * p.1.card * p.2.card :=
        Finset.sum_coe_sort I (fun p => d p ^ 2 * (p.1.card : ℝ) * (p.2.card : ℝ))
      rw [he]
      dsimp [b]
      ring

end SigmaModel

