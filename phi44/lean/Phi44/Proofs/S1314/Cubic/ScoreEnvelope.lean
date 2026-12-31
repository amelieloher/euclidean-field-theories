module

public import Phi44.Proofs.S1314.Cubic.QuarticLocalization

/-!
# Envelope for the nonlinear score

The Hessian estimate supplies the first derivative. The next two
derivatives combine the quartic profile bounds and the expansion
remainder at lines 4812–4813.
-/

open Matrix Real
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

@[expose] public noncomputable def cubicScore
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (H : TorusField N → ℝ)
    (j : TorusSite N) (φ : TorusField N) : ℝ :=
  sitePartial j H φ - (A *ᵥ φ) j

private theorem score_smooth {F : TorusField N → ℝ} (hF : ContDiff ℝ ∞ F) (i : TorusSite N) :
    ContDiff ℝ ∞ (sitePartial i F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem entry2_eq {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H) (i j : TorusSite N) :
    (fun φ => derivEntry 2 H φ ![i, j]) = sitePartial i (sitePartial j H) := by
  rw [show (![i, j] : Fin 2 → TorusSite N) = Fin.cons i (Fin.cons j Fin.elim0) by ext a; fin_cases a <;> rfl,
    cubic_derivEntry_cons hH, cubic_derivEntry_one]

private theorem entry3_eq {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H) (i j k : TorusSite N) :
    (fun φ => derivEntry 3 H φ ![i, j, k]) = sitePartial i (sitePartial j (sitePartial k H)) := by
  rw [show (![i, j, k] : Fin 3 → TorusSite N) = Fin.cons i ![j, k] by ext a; fin_cases a <;> rfl,
    cubic_derivEntry_cons hH, entry2_eq hH]

private theorem entry4_eq {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H) (i j k l : TorusSite N) :
    (fun φ => derivEntry 4 H φ ![i, j, k, l]) =
      sitePartial i (sitePartial j (sitePartial k (sitePartial l H))) := by
  rw [show (![i, j, k, l] : Fin 4 → TorusSite N) = Fin.cons i ![j, k, l] by ext a; fin_cases a <;> rfl,
    cubic_derivEntry_cons hH, entry3_eq hH]

private theorem partial_add' {F G : TorusField N → ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (i : TorusSite N) :
    sitePartial i (F + G) = sitePartial i F + sitePartial i G := by
  funext φ
  unfold sitePartial
  rw [((hF.differentiable (by simp) φ).hasFDerivAt.add (hG.differentiable (by simp) φ).hasFDerivAt).fderiv]
  rfl

private theorem partial_sub' {F G : TorusField N → ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (i : TorusSite N) :
    sitePartial i (F - G) = sitePartial i F - sitePartial i G := by
  funext φ
  unfold sitePartial
  rw [((hF.differentiable (by simp) φ).hasFDerivAt.sub (hG.differentiable (by simp) φ).hasFDerivAt).fderiv]
  rfl

omit [NeZero N] in
private theorem partial_const' (a : ℝ) (i : TorusSite N) :
    sitePartial i (fun _ : TorusField N => a) = fun _ => 0 := by
  ext φ
  simp [sitePartial]

private theorem row_smooth (A : Matrix (TorusSite N) (TorusSite N) ℝ) (j : TorusSite N) :
    ContDiff ℝ ∞ (fun φ => (A *ᵥ φ) j) :=
  ((ContinuousLinearMap.proj j).comp A.mulVecLin.toContinuousLinearMap).contDiff

private theorem row_partial (A : Matrix (TorusSite N) (TorusSite N) ℝ) (i j : TorusSite N) :
    sitePartial i (fun φ => (A *ᵥ φ) j) = fun _ => A j i := by
  let L : TorusField N →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp A.mulVecLin.toContinuousLinearMap
  funext φ
  change fderiv ℝ L φ (Pi.single i (1 : ℝ)) = _
  rw [L.fderiv]
  change (A *ᵥ Pi.single i 1) j = _
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For the reference precision the derivative of the score is the
Hessian error, with the original two sites in the brackets. -/
public theorem cubic_score_first {A : Matrix (TorusSite N) (TorusSite N) ℝ} (hA : A.IsSymm)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H) (i j : TorusSite N) (φ : TorusField N) :
    sitePartial i (cubicScore A H j) φ = hessian H φ i j - A i j := by
  have he : cubicScore A H j = sitePartial j H - fun ψ => (A *ᵥ ψ) j := rfl
  rw [he, partial_sub' (score_smooth hH j) (row_smooth A j), row_partial]
  change sitePartial i (sitePartial j H) φ - A j i = derivEntry 2 H φ ![i, j] - A i j
  rw [← entry2_eq hH i j, hA.apply j i]

/-- The order-two and order-three derivatives of the cubic comparison
score split into the expansion remainder and the quartic derivatives. -/
public theorem cubic_score_higher {b : ℕ} [NeZero b] (m : ℕ) {ν t g : ℝ}
    (hC : (refCov b m N ν t).PosDef) {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    (i j k l : TorusSite N) (φ : TorusField N) :
    let A := (refCov b m N ν t)⁻¹
    let V := quarticPart b m N ν t g
    let R := expandRemainder b m N ν t g H
    (sitePartial j (sitePartial i (cubicScore A H k)) φ =
      derivEntry 3 R φ ![j, i, k] + sitePartial j (sitePartial i (sitePartial k V)) φ) ∧
    (sitePartial l (sitePartial j (sitePartial i (cubicScore A H k))) φ =
      derivEntry 4 R φ ![l, j, i, k] + sitePartial l (sitePartial j (sitePartial i (sitePartial k V))) φ) := by
  intro A V R
  let Q := cubicQuadratic A
  let Z : TorusField N → ℝ := fun _ => H 0
  have hA : A.IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posDef_inv_iff.mpr hC).isHermitian.eq
  have hQ : ContDiff ℝ ∞ Q := cubic_quadratic_contDiff A
  have hV : ContDiff ℝ ∞ V := by
    change ContDiff ℝ ∞ (quarticPart b m N ν t g)
    unfold quarticPart
    have hL (x : TorusSite (b ^ (m - 0) * N)) :
        ContDiff ℝ ∞ (fun φ : TorusField N => (condMean b 0 m N ν t *ᵥ φ) x) :=
      ((ContinuousLinearMap.proj x).comp (condMean b 0 m N ν t).mulVecLin.toContinuousLinearMap).contDiff
    exact contDiff_const.mul (ContDiff.sum fun x _ =>
      ((hL x).pow 4).sub (contDiff_const.mul ((hL x).pow 2)))
  have hR : ContDiff ℝ ∞ R := by
    change ContDiff ℝ ∞ (H - Z - Q - V)
    exact ((hH.sub contDiff_const).sub hQ).sub hV
  have hH' : H = (R + V) + Q + Z := by
    funext ψ
    change H ψ = ((H ψ - H 0 - Q ψ - V ψ) + V ψ) + Q ψ + H 0
    ring
  have hscore : cubicScore A H k = sitePartial k R + sitePartial k V := by
    unfold cubicScore
    have hZ : ContDiff ℝ ∞ Z := contDiff_const
    have hz : sitePartial k Z = 0 := partial_const' (H 0) k
    rw [hH', partial_add' (F := R + V + Q) (G := Z) ((hR.add hV).add hQ) hZ, hz, add_zero,
      partial_add' (F := R + V) (G := Q) (hR.add hV) hQ, partial_add' hR hV]
    have hq : sitePartial k Q = fun ψ => (A *ᵥ ψ) k := funext (cubic_quadratic_partial A hA k)
    rw [hq]
    funext ψ
    simp only [Pi.add_apply, add_sub_cancel_right]
  have h₂ : sitePartial j (sitePartial i (cubicScore A H k)) =
      sitePartial j (sitePartial i (sitePartial k R)) + sitePartial j (sitePartial i (sitePartial k V)) := by
    rw [hscore, partial_add' (score_smooth hR k) (score_smooth hV k),
      partial_add' (score_smooth (score_smooth hR k) i) (score_smooth (score_smooth hV k) i)]
  have h₃ : sitePartial l (sitePartial j (sitePartial i (cubicScore A H k))) =
      sitePartial l (sitePartial j (sitePartial i (sitePartial k R))) +
        sitePartial l (sitePartial j (sitePartial i (sitePartial k V))) := by
    rw [h₂, partial_add' (score_smooth (score_smooth (score_smooth hR k) i) j)
      (score_smooth (score_smooth (score_smooth hV k) i) j)]
  constructor
  · rw [h₂, ← entry3_eq hR j i k]
    rfl
  · rw [h₃, ← entry4_eq hR l j i k]
    rfl

end Phi44.Proofs
