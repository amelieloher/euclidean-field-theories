module

public import SigmaModel.Proofs.Obs.Isometry.RowFactor
public import SigmaModel.Proofs.Obs.Isometry.Conjugation

/-!
# Equivariance of curl factors from uniqueness (L946, L990–L1006, L6699–L6704).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold

local infixr:75 " ⬝ " => kerMul

/-- Curl division respects signed reindexing, including the orientation sign
of a reflected plaquette. -/
theorem factor_equivariant {X X' : Type}
    {J : X → Lattice → ℝ} {J' : X' → Lattice → ℝ}
    {K : X → EdgeOf Lattice → ℝ} {K' : X' → EdgeOf Lattice → ℝ}
    (ex : X → X') (ey : Lattice ≃ Lattice) (ee : EdgeOf Lattice ≃ EdgeOf Lattice)
    (sx : X → ℝ) (sy : Lattice → ℝ) (se : EdgeOf Lattice → ℝ)
    (hsx : ∀ x, sx x * sx x = 1) (hsy : ∀ y, sy y * sy y = 1)
    (hse : ∀ e, se e * se e = 1)
    (hsyn : ∀ y, ‖sy y‖ = 1)
    (hJ : ∀ x, Summable (J x)) (hJ' : ∀ x, Summable (J' x))
    (hfactor : J ⬝ curlKer = K) (hfactor' : J' ⬝ curlKer = K')
    (hcurl : ∀ y e, curlKer (ey y) (ee e) = sy y * se e * curlKer y e)
    (hK : ∀ x e, K' (ex x) (ee e) = sx x * se e * K x e) :
    ∀ x y, J' (ex x) (ey y) = sx x * sy y * J x y := by
  let L (x : X) (y : Lattice) := sx x * sy y * J' (ex x) (ey y)
  have hL (x : X) : Summable (L x) := by
    apply Summable.of_norm
    have h := ((ey.summable_iff.mpr (hJ' (ex x)).norm).mul_left ‖sx x‖)
    simpa only [L, norm_mul, hsyn, mul_one, Function.comp_apply] using h
  have hLf : L ⬝ curlKer = K := by
    funext x e
    have h := congrFun (congrFun hfactor' (ex x)) (ee e)
    change (∑' y, J' (ex x) y * curlKer y (ee e)) = _ at h
    rw [← ey.tsum_eq] at h
    simp only [hcurl, hK] at h
    have he : (∑' y, J' (ex x) (ey y) * (sy y * se e * curlKer y e)) =
        se e * ∑' y, sy y * J' (ex x) (ey y) * curlKer y e := by
      rw [← tsum_mul_left]
      apply tsum_congr; intro y; ring
    rw [he] at h
    have hn : se e ≠ 0 := by
      intro hz; have hh := hse e; rw [hz, zero_mul] at hh; norm_num at hh
    have hh := mul_left_cancel₀ hn (show
        se e * (∑' y, sy y * J' (ex x) (ey y) * curlKer y e) =
          se e * (sx x * K x e) by rw [h]; ring)
    calc
      _ = sx x * ∑' y, sy y * J' (ex x) (ey y) * curlKer y e := by
        simp only [kerMul, L, mul_assoc, tsum_mul_left]
      _ = K x e := by rw [hh, ← mul_assoc, hsx, one_mul]
  have hEq := curl_factor_unique hL hJ (hLf.trans hfactor.symm)
  intro x y
  have h := congrFun (congrFun hEq x) y
  change sx x * sy y * J' (ex x) (ey y) = J x y at h
  have hh := congrArg (fun z => sx x * sy y * z) h
  rw [show sx x * sy y * (sx x * sy y * J' (ex x) (ey y)) =
    (sx x * sx x) * (sy y * sy y) * J' (ex x) (ey y) by ring,
    hsx, hsy, one_mul, one_mul] at hh
  exact hh

/-- A repeated curl factor is uniquely determined if its rows and columns are
absolutely summable. -/
theorem double_factor_unique {A B : Lattice → Lattice → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) (hcurl : AbsBound curlKer)
    (h : kerMul (kerT curlKer) (kerMul A curlKer) =
      kerMul (kerT curlKer) (kerMul B curlKer)) : A = B := by
  have he : kerMul (kerT curlKer) A = kerMul (kerT curlKer) B := by
    apply curl_factor_unique
      (fun x => ((hcurl.transpose.mul hA).2.row x).of_norm)
      (fun x => ((hcurl.transpose.mul hB).2.row x).of_norm)
    rwa [kerMul_assoc hcurl.transpose hA hcurl, kerMul_assoc hcurl.transpose hB hcurl]
  have he' := congrArg kerT he
  rw [transpose_mul, transpose_mul, transpose_transpose] at he'
  have hEq := curl_factor_unique
    (fun x => (hA.col x).of_norm) (fun x => (hB.col x).of_norm) he'
  exact congrArg kerT hEq

end SigmaModel.ObsIsometry
