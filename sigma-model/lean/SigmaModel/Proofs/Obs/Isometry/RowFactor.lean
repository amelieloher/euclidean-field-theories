module

public import SigmaModel.Proofs.Obs.Isometry.RowDivision
public import SigmaModel.Proofs.Obs.Isometry.CurlKernel
public import SigmaModel.Proofs.Obs.Isometry.DepthZero

/-!
# Row-wise curl factorization of exponentially summable kernels (L990–L993).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

/-- An absolutely summable lattice function invariant under a nonzero coordinate
translation vanishes. -/
theorem summable_backward_zero (f : Lattice → ℝ) (hf : Summable f) (i : Fin 2)
    (he : ∀ z, f (z - unitStep i) = f z) : f = 0 := by
  funext z
  let e (n : ℤ) : Lattice := z + Pi.single i n
  have hi : Function.Injective e := by
    intro m n h
    have h' := congrFun h i
    simpa [e] using h'
  have hs := hf.comp_injective hi
  have hstep (n : ℤ) : e (n - 1) = e n - unitStep i := by
    simp only [e, unitStep, Pi.single_sub]
    abel
  have hc (n : ℤ) : f (e n) = f (e 0) := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      have h := he (e ((n : ℤ) + 1))
      rw [← hstep, add_sub_cancel_right, ih] at h
      exact h.symm
    | pred n ih => rw [hstep, he, ih]
  have hconst : Summable fun _ : ℤ => f (e 0) := hs.congr hc
  simpa [e] using (summable_const_iff _).mp hconst

/-- Uniqueness of a row curl coefficient with summable rows. -/
theorem curl_factor_unique {X : Type} {J K : X → Lattice → ℝ}
    (hJ : ∀ x, Summable (J x)) (hK : ∀ x, Summable (K x))
    (he : J ⬝ curlKer = K ⬝ curlKer) : J = K := by
  funext x y
  have h (z : Lattice) := congrFun (congrFun he x) (z, 1)
  simp only [curl_right, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
  have hz : (fun z => J x z - K x z) = 0 :=
    summable_backward_zero _ ((hJ x).sub (hK x)) 0 (fun z => by linarith only [h z])
  exact sub_eq_zero.mp (congrFun hz y)

/-- A common factor map for rows centred at arbitrary lattice anchors. -/
theorem kernel_curl_factor (a : ℝ) (ha : 0 < a) :
    ∃ (D : (Lattice → Fin 2 → ℝ) → Lattice → ℝ) (b C : ℝ), 0 < b ∧ 0 < C ∧
      (∀ (X : Type) (q : X → Lattice) (K : X → EdgeOf Lattice → ℝ) (B : ℝ),
        AbsBound K →
        (∀ x, Summable (fun e => Real.exp (a * euclNorm (q x - e.1)) * ‖K x e‖) ∧
          (∑' e, Real.exp (a * euclNorm (q x - e.1)) * ‖K x e‖) ≤ B) →
        K ⬝ gradKer unitStep = 0 →
        let J := fun x y => D (fun z i => K x (q x + z, i)) (y - q x)
        J ⬝ curlKer = K ∧
        ∀ x, Summable (fun y => Real.exp (b * euclNorm (q x - y)) * ‖J x y‖) ∧
          (∑' y, Real.exp (b * euclNorm (q x - y)) * ‖J x y‖) ≤ C * B) ∧
      ∀ (X : Type) (q : X → Lattice) (K K' : X → EdgeOf Lattice → ℝ) (B : ℝ),
        (∀ x, ∃ M, Summable (fun e => Real.exp (a * euclNorm (q x - e.1)) * ‖K x e‖) ∧
          (∑' e, Real.exp (a * euclNorm (q x - e.1)) * ‖K x e‖) ≤ M) →
        (∀ x, ∃ M, Summable (fun e => Real.exp (a * euclNorm (q x - e.1)) * ‖K' x e‖) ∧
          (∑' e, Real.exp (a * euclNorm (q x - e.1)) * ‖K' x e‖) ≤ M) →
        (∀ x, Summable (fun e => Real.exp (a * euclNorm (q x - e.1)) * ‖K x e - K' x e‖) ∧
          (∑' e, Real.exp (a * euclNorm (q x - e.1)) * ‖K x e - K' x e‖) ≤ B) →
        let J := fun x y => D (fun z i => K x (q x + z, i)) (y - q x)
        let J' := fun x y => D (fun z i => K' x (q x + z, i)) (y - q x)
        ∀ x, Summable (fun y => Real.exp (b * euclNorm (q x - y)) * ‖J x y - J' x y‖) ∧
          (∑' y, Real.exp (b * euclNorm (q x - y)) * ‖J x y - J' x y‖) ≤ C * B := by
  obtain ⟨D, b, C, hb, hC, hD, hdiff⟩ := row_curl_division a ha
  have hcoef (q : Lattice) (K K' : EdgeOf Lattice → ℝ) (B : ℝ)
      (h : Summable (fun e => Real.exp (a * euclNorm (q - e.1)) * ‖K e - K' e‖) ∧
        (∑' e, Real.exp (a * euclNorm (q - e.1)) * ‖K e - K' e‖) ≤ B) (i : Fin 2) :
      FormDistLe (fun z => K (q + z, i)) (fun z => K' (q + z, i)) a B := by
    classical
    intro S
    let E (z : Lattice) : EdgeOf Lattice := (q + z, i)
    have hi : Function.Injective E := by
      intro x y he
      exact add_left_cancel (congrArg Prod.fst he)
    have hh := h.1.sum_le_tsum (S.image E) (fun _ _ => by positivity)
    rw [Finset.sum_image hi.injOn] at hh
    simp only [E, show ∀ z : Lattice, q - (q + z) = -z from fun z => by abel,
      ObsEdgeLift.euclNorm_neg, Real.norm_eq_abs] at hh
    exact hh.trans h.2
  have hsum {F F' : Lattice → ℝ} {B : ℝ} (q : Lattice) (h : FormDistLe F F' b B) :
      Summable (fun y => Real.exp (b * euclNorm (q - y)) *
        ‖F (y - q) - F' (y - q)‖) ∧
      (∑' y, Real.exp (b * euclNorm (q - y)) * ‖F (y - q) - F' (y - q)‖) ≤ B := by
    let f (z : Lattice) := Real.exp (b * euclNorm z) * |F z - F' z|
    have hf : Summable f := summable_of_sum_le (fun _ => by dsimp [f]; positivity) h
    have ht : (∑' z, f z) ≤ B := Real.tsum_le_of_sum_le (fun _ => by dsimp [f]; positivity) h
    let E := Equiv.subRight q
    have he (y : Lattice) : euclNorm (q - y) = euclNorm (y - q) := euclNorm_sub_comm _ _
    simp only [he, Real.norm_eq_abs]
    exact ⟨E.summable_iff.mpr hf, (E.tsum_eq f).trans_le ht⟩
  refine ⟨D, b, C, hb, hC, ?_, ?_⟩
  · intro X q K B hK hk hz
    let R (x : X) (z : Lattice) (i : Fin 2) := K x (q x + z, i)
    let J (x : X) (y : Lattice) := D (R x) (y - q x)
    have hr x i : FormDistLe (fun z => R x z i) 0 a B := by
      apply hcoef (q x) (K x) 0 B
      simpa only [Pi.zero_apply, sub_zero] using hk x
    have hzero x z : R x (z - unitStep 0) 0 - R x z 0 +
        R x (z - unitStep 1) 1 - R x z 1 = 0 := by
      have he : kerMul (kerT (gradKer unitStep)) (kerT K) = 0 := by
        rw [← transpose_mul, hz]
        rfl
      have hh := congrFun (congrFun he (q x + z)) x
      rw [grad_transpose_apply hK.transpose, Fin.sum_univ_two] at hh
      simp only [R, kerT, Pi.zero_apply, add_sub_assoc] at hh ⊢
      linarith only [hh]
    have h x := hD B (R x) (hr x) (hzero x)
    refine ⟨?_, ?_⟩
    · funext x e
      obtain ⟨y, i⟩ := e
      rw [curl_right]
      have h₀ := (h x).2 (y - q x)
      have h₁ (i : Fin 2) : y - unitStep i - q x = y - q x - unitStep i := by abel
      fin_cases i
      · change J x y - J x (y - unitStep 1) = K x (y, 0)
        simpa [J, R, h₁, show q x + (y - q x) = y by abel] using h₀.1.symm
      · change J x (y - unitStep 0) - J x y = K x (y, 1)
        simpa [J, R, h₁, show q x + (y - q x) = y by abel] using h₀.2.symm
    · intro x
      simpa only [J, R, Pi.zero_apply, sub_zero] using hsum (q x) (h x).1
  · intro X q K K' B hK hK' hd
    let R (x : X) (z : Lattice) (i : Fin 2) := K x (q x + z, i)
    let R' (x : X) (z : Lattice) (i : Fin 2) := K' x (q x + z, i)
    dsimp only
    intro x
    obtain ⟨M, hM⟩ := hK x
    obtain ⟨M', hM'⟩ := hK' x
    have hR : ∀ i, FormDistLe (fun z => R x z i) 0 a M := by
      intro i
      apply hcoef (q x) (K x) 0 M
      simpa only [Pi.zero_apply, sub_zero] using hM
    have hR' : ∀ i, FormDistLe (fun z => R' x z i) 0 a M' := by
      intro i
      apply hcoef (q x) (K' x) 0 M'
      simpa only [Pi.zero_apply, sub_zero] using hM'
    exact hsum (q x) (hdiff B (R x) (R' x) ⟨M, hR⟩ ⟨M', hR'⟩
      (fun i => hcoef (q x) (K x) (K' x) B (hd x) i))

end SigmaModel.ObsIsometry
