module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S7.Ref.ProfileBlocks

/-!
# Composition of block sums along the observation chain

Step 6 moves the spin-to-level block sum through an intermediate
level. The map factorization follows from the same chronological
product as the forward Gaussian mean map.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.TwoGrad

private theorem cast_site_equiv_apply {L N : ℕ} (h : L = N) :
    (⇑(profileSiteEquiv h)) = castSite h := by
  subst N
  rfl

private theorem step_mean_transport (C : ObservationChain) {j n : ℕ}
    (h : j = n) (hj : j ≤ C.M) (hn : n ≤ C.M) :
    (C.stepMean j hj).submatrix (castSite (congrArg C.extSide (congrArg (· + 1) h.symm)))
      (castSite (congrArg C.extSide h.symm)) = C.stepMean n hn := by
  subst n
  rfl

private theorem mean_map_split (C : ObservationChain) (e d q : ℕ)
    (h : e + d + q ≤ C.M + 1) :
    (C.meanMap e (d + q) (by omega)).submatrix
      (castSite (congrArg C.extSide (Nat.add_assoc e d q))) id =
      C.meanMap (e + d) q h * C.meanMap e d (by omega) := by
  induction q with
  | zero =>
    rw [ObservationChain.meanMap, Matrix.one_mul]
    rfl
  | succ q ih =>
    have he : e + (d + q) = e + d + q := (Nat.add_assoc e d q).symm
    change (C.meanMap e (d + q + 1) (by omega)).submatrix
      (castSite (congrArg C.extSide (congrArg (· + 1) he.symm))) id = _
    rw [ObservationChain.meanMap,
      Matrix.submatrix_mul _ _ _
        (profileSiteEquiv (congrArg C.extSide he.symm)) id
        (profileSiteEquiv (congrArg C.extSide he.symm)).bijective,
      cast_site_equiv_apply]
    have hs := step_mean_transport C he (by omega) (by omega)
    rw [hs, ih (by omega), ObservationChain.meanMap, Matrix.mul_assoc]

/-- Factor the normalized block sums, including the spin step. -/
public theorem block_sum_split (C : ObservationChain) (e d q : ℕ)
    (h : e + d + q ≤ C.M + 1) :
    (C.blockSum e (d + q) (by omega)).submatrix
      (castSite (congrArg C.extSide (Nat.add_assoc e d q))) id =
      C.blockSum (e + d) q h * C.blockSum e d (by omega) := by
  have hb : (0 : ℝ) < C.b := by exact_mod_cast C.b_pos
  have hl (n : ℕ) : 0 < C.extEll n := by
    cases n with
    | zero => exact zero_lt_one
    | succ n => exact pow_pos hb n
  rw [ObservationChain.blockSum, ObservationChain.blockSum, ObservationChain.blockSum]
  change (C.extEll (e + (d + q)) / C.extEll e) •
      (C.meanMap e (d + q) _).submatrix _ id = _
  rw [mean_map_split C e d q h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have he : C.extEll (e + (d + q)) = C.extEll (e + d + q) := congrArg C.extEll (Nat.add_assoc e d q).symm
  rw [he]
  field_simp [(hl e).ne', (hl (e + d)).ne']

private theorem matrix_transport_start (C : ObservationChain) {e e' : ℕ}
    (h : e = e') (q : ℕ) (hq : e' + q ≤ C.M + 1) :
    (C.blockSum e q (by omega)).submatrix
      (castSite (congrArg C.extSide (congrArg (· + q) h.symm))) (castSite (congrArg C.extSide h.symm)) =
    C.blockSum e' q hq := by
  subst e'
  rfl

/-- On the observation types used in Lemma 14.4, the spin-to-level
matrix is the product of the two consecutive normalized sums. -/
public theorem spinBlockSum_factor (C : ObservationChain) (i d : ℕ)
    (hj : i + 1 + d ≤ C.M) :
    let j := i + 1 + d
    let h : i + 1 + (d + 1) ≤ C.M + 1 := by omega
    C.spinBlockSum j hj =
      (show Matrix (TorusSite (C.side j)) (TorusSite (C.side i)) ℝ from
        C.blockSum (i + 1) (d + 1) h) * C.spinBlockSum i (by omega) := by
  intro j h
  have e : 0 + (i + 1) = i + 1 := Nat.zero_add _
  let f := congrArg C.extSide e.symm
  let f' := congrArg C.extSide (congrArg (· + (d + 1)) e.symm)
  have he := block_sum_split C 0 (i + 1) (d + 1) (by omega)
  have ht := congrArg (fun A => A.submatrix (castSite f') id) he
  rw [submatrix_submatrix,
    Matrix.submatrix_mul _ _ _ (profileSiteEquiv f) id (profileSiteEquiv f).bijective,
    cast_site_equiv_apply] at ht
  have hcomp {L N P : ℕ} (e : L = N) (e' : N = P) :
      castSite e' ∘ castSite e = castSite (e.trans e') := by
    subst P; subst N; rfl
  rw [hcomp, matrix_transport_start C e (d + 1) h] at ht
  have hSpin (l : ℕ) (hl : l ≤ C.M) :
      C.spinBlockSum l hl =
        (C.blockSum 0 (l + 1) (by omega)).submatrix (castSite (C.extSide_spins l).symm) id := by
    ext x y
    rfl
  rw [hSpin j hj, hSpin i (by omega)]
  exact ht

end Phi44.Proofs.TwoGrad
