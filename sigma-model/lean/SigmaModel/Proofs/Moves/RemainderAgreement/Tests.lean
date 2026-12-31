module

public import SigmaModel.Proofs.Moves.RemainderAgreement.Match
public import SigmaModel.Proofs.Moves.RemainderAgreement.Quadratic
public import SigmaModel.Proofs.Moves.RemainderAgreement.AlignmentTest
public import SigmaModel.Proofs.Compact.Quartic.Taylor

/-! Constant-field tests for the matrix entries of P2:L1186. -/

public section

namespace SigmaModel.CompactRemainder

open Compact CompactMinimumComparison

noncomputable section

private def rectDiff {X : Type*} [DecidableEq X] {n : ℕ}
    (F : Config X n → ℝ) (e p : Sph n) (x y : X) : ℝ :=
  let q : Config X n := fun _ => e
  let qx := Function.update q x p
  let qy := Function.update q y p
  let qxy := Function.update qy x p
  F qxy - F qy - (F qx - F q)

private theorem rectDiff_sub {X : Type*} [DecidableEq X] {n : ℕ}
    (F G : Config X n → ℝ) (e p : Sph n) (x y : X) :
    rectDiff (fun q => F q - G q) e p x y =
      rectDiff F e p x y - rectDiff G e p x y := by
  simp only [rectDiff]
  ring

private theorem update_close {X : Type*} [DecidableEq X] {n : ℕ}
    (q : Config X n) (e p : Sph n) (x : X) (B : ℝ)
    (hq : ∀ y, ‖(q y : Amb n) - e‖ ≤ B) (hp : ‖(p : Amb n) - e‖ ≤ B) :
    ∀ y, ‖(Function.update q x p y : Amb n) - e‖ ≤ B := by
  intro y
  by_cases hy : y = x
  · simpa [hy] using hp
  · simpa [Function.update_of_ne hy] using hq y

private theorem chart_of_close {R n : ℕ} {τ B : ℝ} (e : Sph n)
    (q : Config (Site R R) n) (h : 2 * B < τ)
    (hq : ∀ y, ‖(q y : Amb n) - e‖ ≤ B) : q ∈ chart τ := by
  intro bond
  unfold chord
  refine (norm_sub_le_norm_sub_add_norm_sub _ (e : Amb n) _).trans_lt ?_
  rw [norm_sub_rev (e : Amb n)]
  linarith [hq bond.1, hq bond.tip]

private theorem update_transport {X : Type*} [DecidableEq X] {n : ℕ}
    (E : X ≃ X) (q q' : Config X n) (h : ∀ x, q x = q' (E x))
    (x : X) (p : Sph n) (y : X) :
    Function.update q x p y = Function.update q' (E x) p (E y) := by
  by_cases hy : y = x
  · simp [hy]
  · simp [Function.update_of_ne hy, Function.update_of_ne (E.injective.ne hy), h y]

private theorem test_increment {R n : ℕ} [NeZero R] {τ C rate : ℝ} {s₀ s : ℕ}
    {A A' : Finset (Site R R)} {U : Config (Site R R) n → ℝ}
    (hinc : IncrementMatch true τ C rate s₀ U U) (hs : s₀ ≤ s)
    (m : Match A A' s) (hm : m.sameGrid = true) {x : Site R R} (hx : x ∈ A)
    (q q' : Config (Site R R) n) (p : Sph n)
    (h : ∀ y, q y = q' (matchEquiv m y))
    (hq : q ∈ chart τ) (hq' : q' ∈ chart τ)
    (hp : Function.update q x p ∈ chart τ)
    (hp' : Function.update q' (matchEquiv m x) p ∈ chart τ) :
    |(U (Function.update q x p) - U q) -
      (U (Function.update q' (matchEquiv m x) p) - U q')| ≤ C * Real.exp (-rate * s) := by
  have H := hinc {x} {matchEquiv m x} s hs (singletonMatch m hm hx)
    (singletonMatch_sameGrid m hm hx) q (Function.update q x p)
    q' (Function.update q' (matchEquiv m x) p) hq hp hq' hp'
    (fun y hy => by simp [Function.update_of_ne (show y ≠ x by simpa using hy)])
    (fun y hy => by
      simp [Function.update_of_ne (show y ≠ matchEquiv m x by simpa using hy)])
    (fun y => by
      rw [singletonMatch_apply]
      exact h y)
    (fun y => by
      change Function.update q x p y =
        Function.update q' (matchEquiv m x) p ((singletonMatch m hm hx).equiv y)
      rw [singletonMatch_apply]
      exact update_transport _ _ _ h x p y)
  simpa using H

private theorem rectDiff_match {R n : ℕ} [NeZero R] {τ C rate : ℝ} {s₀ s : ℕ}
    {A A' : Finset (Site R R)} {U : Config (Site R R) n → ℝ}
    (hinc : IncrementMatch true τ C rate s₀ U U) (hs : s₀ ≤ s)
    (m : Match A A' s) (hm : m.sameGrid = true) {x : Site R R} (hx : x ∈ A)
    (y : Site R R) (e p : Sph n) {B : ℝ}
    (hB : 0 ≤ B) (hτ : 2 * B < τ) (hp : ‖(p : Amb n) - e‖ ≤ B) :
    |rectDiff U e p x y - rectDiff U e p (matchEquiv m x) (matchEquiv m y)| ≤
      2 * C * Real.exp (-rate * s) := by
  let q : Config (Site R R) n := fun _ => e
  have hc : ∀ z, ‖(q z : Amb n) - e‖ ≤ B := by simpa [q]
  have hc₁ (z : Site R R) := update_close q e p z B hc hp
  have hc₂ (z w : Site R R) := update_close (Function.update q z p) e p w B (hc₁ z) hp
  have hq := chart_of_close e q hτ hc
  have h₁ := test_increment hinc hs m hm hx
    (Function.update q y p) (Function.update q (matchEquiv m y) p) p
    (update_transport (matchEquiv m) q q (fun _ => rfl) y p)
    (chart_of_close _ _ hτ (hc₁ y)) (chart_of_close _ _ hτ (hc₁ _))
    (chart_of_close _ _ hτ (hc₂ y x)) (chart_of_close _ _ hτ (hc₂ _ _))
  have h₂ := test_increment hinc hs m hm hx q q p (fun _ => rfl) hq hq
    (chart_of_close _ _ hτ (hc₁ x)) (chart_of_close _ _ hτ (hc₁ _))
  unfold rectDiff
  have h := abs_sub_le
    (U (Function.update (Function.update q y p) x p) - U (Function.update q y p) -
      (U (Function.update (Function.update q (matchEquiv m y) p) (matchEquiv m x) p) -
        U (Function.update q (matchEquiv m y) p))) 0
    (U (Function.update q x p) - U q -
      (U (Function.update q (matchEquiv m x) p) - U q))
  simp only [sub_zero, zero_sub, abs_neg] at h
  dsimp only [q] at h₁ h₂ h
  convert h.trans (add_le_add h₁ h₂) using 1 <;> ring_nf

private theorem rectDiff_remainder {R n : ℕ} [NeZero R] {τ h D : ℝ}
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (hh : 0 < h) (hτ : 4 * h < τ) (hh1 : h < 1 / 4) (hD : 0 ≤ D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (e : Sph n) (v : Bg.SpinTangent e) (hv : ‖v‖ = 1) (hv' : ‖h • v‖ ≤ 1)
    (x y : Site R R) (hxy : x ≠ y)
    (hjet : ∀ q ∈ chart τ, (∀ bond, chord q bond ≤ 4 * h) →
      ∀ z (w : Amb n), ‖w‖ ≤ 1 → |jet (remainder K U) q ![z] ![w]| ≤ D * (4 * h)^3) :
    |rectDiff (remainder K U) e (tiltedSpin e v h hv') x y| ≤ 384 * D * h ^ 4 := by
  let p := tiltedSpin e v h hv'
  let q : Config (Site R R) n := fun _ => e
  have hq : ∀ z, ‖(q z : Amb n) - e‖ ≤ 2 * h := by simp [q, hh.le]
  have hp := (tilted_chord e v hh.le hv hv').2
  have h₁ := remainder_alignment_increment U K hh hτ hh1 hD hU
    e v hv (Function.update q y p) x (by simp [Function.update_of_ne hxy, q])
    (update_close q e p y _ hq hp) (fun z hz hc => hjet z hz hc x)
  have h₂ := remainder_alignment_increment U K hh hτ hh1 hD hU
    e v hv q x rfl hq (fun z hz hc => hjet z hz hc x)
  have he := abs_sub_le
    (remainder K U (Function.update (Function.update q y p) x p) -
      remainder K U (Function.update q y p)) 0
    (remainder K U (Function.update q x p) - remainder K U q)
  rw [sub_zero, zero_sub, abs_neg] at he
  exact he.trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The two-site test, before choosing the displacement amplitude. -/
theorem coefficient_test {R n : ℕ} [NeZero R] {τ h D C rate : ℝ}
    {s₀ s : ℕ} {A A' : Finset (Site R R)}
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (hh : 0 < h) (hτ : 4 * h < τ) (hh1 : h < 1 / 4) (hD : 0 ≤ D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hinc : IncrementMatch true τ C rate s₀ U U) (hs : s₀ ≤ s)
    (m : Match A A' s) (hm : m.sameGrid = true)
    (e : Sph n) (v : Bg.SpinTangent e) (hv : ‖v‖ = 1)
    (hjet : ∀ q ∈ chart τ, (∀ bond, chord q bond ≤ 4 * h) →
      ∀ z (w : Amb n), ‖w‖ ≤ 1 → |jet (remainder K U) q ![z] ![w]| ≤ D * (4 * h)^3)
    {x y : Site R R} (hx : x ∈ A) (hxy : x ≠ y) :
    |symCoeff K x y - symCoeff K (matchEquiv m x) (matchEquiv m y)| * h ^ 2 ≤
      2 * C * Real.exp (-rate * s) + 768 * D * h ^ 4 := by
  have hv' : ‖h • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, hv, mul_one]
    linarith
  let p := tiltedSpin e v h hv'
  have hp := tilted_chord e v hh.le hv hv'
  have hmatch := rectDiff_match hinc hs m hm hx y e p (by positivity)
    (by linarith : 2 * (2 * h) < τ) hp.2
  have h₁ := rectDiff_remainder U K hh hτ hh1 hD hU e v hv hv' x y hxy hjet
  have h₂ := rectDiff_remainder U K hh hτ hh1 hD hU e v hv hv'
    (matchEquiv m x) (matchEquiv m y) ((matchEquiv m).injective.ne hxy) hjet
  have hsub (a b : Site R R) (hab : a ≠ b) :
      rectDiff (remainder K U) e p a b =
        rectDiff U e p a b - symCoeff K a b * ‖(p : Amb n) - e‖ ^ 2 := by
    unfold remainder
    rw [rectDiff_sub]
    congr 1
    exact spinQuadratic_rectangle K e p a b hab
  rw [hsub x y hxy] at h₁
  rw [hsub _ _ ((matchEquiv m).injective.ne hxy)] at h₂
  have hbound :
      |(symCoeff K x y - symCoeff K (matchEquiv m x) (matchEquiv m y)) *
        ‖(p : Amb n) - e‖ ^ 2| ≤ 2 * C * Real.exp (-rate * s) + 768 * D * h ^ 4 := by
    obtain ⟨hml, hmu⟩ := abs_le.mp hmatch
    obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
    obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
    apply abs_le.mpr
    constructor <;> linarith only [hml, hmu, h₁l, h₁u, h₂l, h₂u]
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(p : Amb n) - e‖)] at hbound
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh.le hp.1 2) (abs_nonneg _)).trans hbound

/-- An aligned test can be chosen with unit tangent speed in dimension at least three. -/
theorem exists_unit_tangent (n : ℕ) (hn : 3 ≤ n) :
    ∃ (e : Sph n) (v : Bg.SpinTangent e), ‖v‖ = 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let e : Sph n := ⟨EuclideanSpace.single a (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    norm_num⟩
  let v : Bg.SpinTangent e := ⟨EuclideanSpace.single b (1 : ℝ), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.single, a, b]⟩
  refine ⟨e, v, ?_⟩
  change ‖EuclideanSpace.single b (1 : ℝ)‖ = 1
  rw [PiLp.norm_single]
  norm_num

private theorem scale_test {τ D C rate : ℝ} {s : ℕ} (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hD : 0 ≤ D) {a : ℝ}
    (h : a * (τ / 8 * Real.exp (-(rate / 4) * s)) ^ 2 ≤
      2 * C * Real.exp (-rate * s) +
      768 * D * (τ / 8 * Real.exp (-(rate / 4) * s)) ^ 4) :
    a * τ ^ 2 ≤ (128 * C + 12 * D) * Real.exp (-(rate / 2) * s) := by
  let E := Real.exp (-(rate / 4) * s)
  have hE4 : E ^ 4 = Real.exp (-rate * s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hE2 : E ^ 2 = Real.exp (-(rate / 2) * s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hE : 0 < E := Real.exp_pos _
  rw [← hE4] at h
  change a * (τ / 8 * E) ^ 2 ≤ 2 * C * E ^ 4 + 768 * D * (τ / 8 * E) ^ 4 at h
  have ht : τ ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hτ.le hτ₁.le 4
  have hh : (a * τ ^ 2) * E ^ 2 ≤
      ((128 * C + 12 * D) * E ^ 2) * E ^ 2 := by
    have h' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 12 * D * E ^ 4 by positivity)
    nlinarith only [h, h']
  rw [← hE2]
  exact le_of_mul_le_mul_right hh (sq_pos_of_pos hE)

/-- Matching the increments controls the entries after multiplication by τ².
The test step is τ exp(-rate*s/4)/8, so its entire path lies in the chart
even when the chart radius is smaller than the matching error. -/
theorem coefficient_agreement {R n : ℕ} [NeZero R] {τ D C rate : ℝ}
    {s₀ s : ℕ} {A A' : Finset (Site R R)}
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (hn : 3 ≤ n) (hτ : 0 < τ) (hτ₁ : τ < 1) (hD : 0 ≤ D) (hrate : 0 < rate)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hinc : IncrementMatch true τ C rate s₀ U U) (hs : s₀ ≤ s)
    (m : Match A A' s) (hm : m.sameGrid = true)
    (hjet : ∀ q ∈ chart τ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (∀ bond, chord q bond ≤ u) →
      ∀ z (w : Amb n), ‖w‖ ≤ 1 → |jet (remainder K U) q ![z] ![w]| ≤ D * u^3)
    {x y : Site R R} (hx : x ∈ A) (hxy : x ≠ y) :
    |symCoeff K x y - symCoeff K (matchEquiv m x) (matchEquiv m y)| * τ ^ 2 ≤
      (128 * C + 12 * D) * Real.exp (-(rate / 2) * s) := by
  obtain ⟨e, v, hv⟩ := exists_unit_tangent n hn
  let h := τ / 8 * Real.exp (-(rate / 4) * s)
  have hh : 0 < h := by dsimp [h]; positivity
  have he : Real.exp (-(rate / 4) * s) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg s))
  have hh' : h ≤ τ / 8 := by
    exact mul_le_of_le_one_right (by positivity) he
  have h₁ : 4 * h < τ := by linarith
  have h₂ : h < 1 / 4 := by linarith
  have hb := coefficient_test U K hh h₁ h₂ hD hU hinc hs m hm e v hv
    (fun q hq hc => hjet q hq (4 * h) (by positivity) (by linarith) hc) hx hxy
  exact scale_test hτ hτ₁ hD hb

end
end SigmaModel.CompactRemainder
