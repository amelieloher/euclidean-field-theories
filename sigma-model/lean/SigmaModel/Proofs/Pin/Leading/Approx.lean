module

public import SigmaModel.Proofs.Pin.Leading.Angle
public import SigmaModel.Proofs.Pin.Small.AffineTensor

/-! PinTensorLeading, L4463–L4483. Uniform finite inverse approximation on the
inner box by the affine vector angle integral. -/

public section

namespace SigmaModel.PinLeading

open Bg Bg.Homotopy LiftInverseVectorError.GaussianContext Filter Matrix Finset
open scoped Matrix

noncomputable section

structure InverseParams where
  C : ℝ
  B : ℝ
  D : ℕ
  A : ℕ
  r : ℕ
  d : ℕ
  hC : 0 < C
  hB : 1 ≤ B

structure InverseInput (p : InverseParams) where
  I : Type
  finite : Fintype I
  dec : DecidableEq I
  s : ℝ
  hs : 1 ≤ s
  P : Matrix I I ℝ
  m : I → ℝ
  W : (I → ℝ) → ℝ
  F : (I → ℝ) → I → ℝ
  M : Matrix I I ℝ
  posDef : letI := finite; letI := dec; P.PosDef
  diag : ∀ i, P i i ≤ p.C
  card : (@Fintype.card I finite : ℝ) ≤ p.B * s ^ p.D
  mean : letI := finite; ‖m‖ ≤ p.B * s ^ (45 : ℕ)
  jetsW : letI := finite; HasPolynomialJets W
  jetsF : letI := finite; ∀ i, HasPolynomialJets (fun z => F z i)
  score : letI := finite; letI := dec; ∀ z i,
    |coordDeriv i W z| ≤ p.B * s ^ p.d * Real.exp (-s)
  source : letI := finite; ∀ z i, |F z i| ≤ p.B * Real.exp (p.A * s)
  matrix : ∀ i j, |M i j| ≤ p.B
  approx : letI := finite; ∀ z, ‖z‖ ≤ s ^ (55 : ℝ) → ∀ i,
    |F z i - F 0 i - (M *ᵥ z) i| ≤ p.B * s ^ p.r * Real.exp (-s / 2)

variable {p : InverseParams}
local instance (x : InverseInput p) : Fintype x.I := x.finite
local instance (x : InverseInput p) : DecidableEq x.I := x.dec

abbrev inverseContext (p : InverseParams) : LiftInverseVectorError.GaussianContext where
  X := InverseInput p
  I := InverseInput.I
  finite := InverseInput.finite
  dec := InverseInput.dec
  s := InverseInput.s
  P := InverseInput.P
  m := InverseInput.m
  C := p.C
  B := p.B
  D := p.D
  hC := p.hC
  hB := zero_lt_one.trans_le p.hB
  hs := InverseInput.hs
  hP := InverseInput.posDef
  hdiag := InverseInput.diag
  hcard := InverseInput.card
  hm := InverseInput.mean

abbrev G (p : InverseParams) := inverseContext p

def source (p : InverseParams) : (G p).Vector := fun x z i => x.F z i - x.F 0 i

def linear (p : InverseParams) : (G p).Vector := fun x z i => (x.M *ᵥ z) i

def error (p : InverseParams) : (G p).Vector := fun x z i => source p x z i - linear p x z i

def score (p : InverseParams) : (G p).Vector := fun x z i => coordDeriv i x.W z

private theorem score_growth (p : InverseParams) : Growth (score p) (-1) := by
  refine Growth.of_bound (fun x i => jets_coordDeriv x.jetsW i) p.B p.d 0
    (Filter.Eventually.of_forall fun x z i => ?_)
  simpa [G, inverseContext, score] using x.score z i

private theorem source_growth (p : InverseParams) : Growth (source p) p.A := by
  refine Growth.of_bound (fun x i => jets_sub (x.jetsF i) (jets_const _)) (2 * p.B) 0 0
    (Filter.Eventually.of_forall fun x z i => ?_)
  simp only [G, inverseContext, source, pow_zero, mul_one]
  linarith [abs_sub (x.F z i) (x.F 0 i), x.source z i, x.source 0 i]

private theorem linear_bound (x : InverseInput p) (z : x.I → ℝ) (i : x.I) :
    |(x.M *ᵥ z) i| ≤ p.B ^ 2 * x.s ^ p.D * ‖z‖ := by
  calc
    _ ≤ ∑ j, |x.M i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : x.I, p.B * ‖z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (x.matrix i j) (norm_le_pi_norm z j) (abs_nonneg _) (by linarith [p.hB])
    _ = (Fintype.card x.I : ℝ) * (p.B * ‖z‖) := by simp
    _ ≤ (p.B * x.s ^ p.D) * (p.B * ‖z‖) :=
      mul_le_mul_of_nonneg_right x.card (by positivity [p.hB])
    _ = _ := by ring

private theorem linear_growth (p : InverseParams) : Growth (linear p) 0 := by
  refine Growth.of_bound (fun x i => ?_) (p.B ^ 2) p.D 1
    (Eventually.of_forall fun x z i => ?_)
  · change HasPolynomialJets (fun z => (x.M *ᵥ z) i)
    have h := jets_affine_coord x.M (0 : x.I → ℝ) i
    simpa only [Pi.add_apply, Pi.zero_apply, zero_add] using h
  · simp only [G, inverseContext, linear, zero_mul, Real.exp_zero, mul_one, pow_one]
    exact (linear_bound x z i).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (by positivity [x.hs]))

private theorem error_growth (p : InverseParams) : Growth (error p) p.A := by
  exact (source_growth p).add ((linear_growth p).mono (Nat.cast_nonneg _)).neg

private theorem source_window (p : InverseParams) : Window (source p) 55 0 := by
  intro ε hε
  filter_upwards [(G p).polynomial_absorb (p.B + p.B ^ 2) (max p.r (p.D + 55)) hε]
    with x hx z hz i
  have he : |error p x z i| ≤ p.B * x.s ^ p.r := by
    refine (x.approx z hz i).trans ?_
    apply mul_le_of_le_one_right (by positivity [p.hB, x.hs])
    exact Real.exp_le_one_iff.mpr (by linarith [x.hs])
  have hl := linear_bound x z i
  have hz' : ‖z‖ ≤ x.s ^ (55 : ℕ) := by exact_mod_cast hz
  have hl' : |linear p x z i| ≤ p.B ^ 2 * x.s ^ (p.D + 55) := by
    rw [pow_add]
    rw [← mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left hz' (by positivity [x.hs]))
  have ht : source p x z i = error p x z i + linear p x z i := by
    simp [error]
  rw [ht, zero_add]
  calc
    _ ≤ |error p x z i| + |linear p x z i| := abs_add_le _ _
    _ ≤ p.B * x.s ^ p.r + p.B ^ 2 * x.s ^ (p.D + 55) := add_le_add he hl'
    _ ≤ (p.B + p.B ^ 2) * x.s ^ max p.r (p.D + 55) := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x.hs (le_max_left _ _))
          (by linarith [p.hB]))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x.hs (le_max_right _ _)) (sq_nonneg _))
    _ ≤ _ := hx

private theorem leading_window (p : InverseParams) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in (G p).eventually, ∀ z, ‖z‖ ≤ x.s ^ (51 : ℝ) →
      ∀ i j, |gaussianG1 x.P x.m (source p x) z i j -
        ((x.P * x.Mᵀ) i j - (x.M * x.P) i j) / 2| ≤
      K * x.s ^ p.r * Real.exp (-x.s / 2) := by
  obtain ⟨K, hK, h⟩ := angle1_precise (error_growth p) (q := -(1/2)) (u := 51)
    (v := 55) (by norm_num) (by norm_num) p.B p.r (by linarith [p.hB])
    (Eventually.of_forall fun x z hz i => by
      change |x.F z i - x.F 0 i - (x.M *ᵥ z) i| ≤ _ 
      rw [show -(1/2 : ℝ) * (G p).s x = -x.s / 2 by change -(1/2 : ℝ) * x.s = _; ring]
      exact x.approx z hz i)
  refine ⟨K,hK, h.mono fun x hx z hz i j => ?_⟩
  have hlin := PinAffineTensor.proof x.I x.P x.posDef x.M x.m 0 z i j
  have hlin' : gaussianG1 x.P x.m (linear p x) z i j =
      ((x.P * x.Mᵀ) i j - (x.M * x.P) i j) / 2 := by
    change gaussianG1 x.P x.m (fun y => x.M *ᵥ y) z i j = _
    simpa only [zero_add] using hlin
  rw [← hlin', ← angle_sub x.P x.m (source p x) (linear p x)
    ((source_growth p).jets x) ((linear_growth p).jets x)]
  change |angle1 (error p) x z (i,j)| ≤ _
  rw [show -x.s / 2 = -(1/2 : ℝ) * x.s by ring]
  exact hx z hz i j

/-- Uniform leading approximation for arbitrary finite inverse order. -/
theorem inverse_approximation (p : InverseParams) (J : ℕ) :
    ∃ K t : ℝ, 0 < K ∧ 1 ≤ t ∧ ∀ (x : InverseInput p), t ≤ x.s →
      ∀ z, ‖z‖ ≤ x.s ^ (51 : ℝ) → ∀ i j,
        |liftInverseVector x.P x.m x.W x.F J z i j -
          ((x.P * x.Mᵀ) i j - (x.M * x.P) i j) / 2| ≤
          K * x.s ^ p.r * Real.exp (-x.s / 2) := by
  obtain ⟨K,hK,hlead⟩ := leading_window p
  have hpos := positive_terms (score_growth p) (source_growth p) (source_window p)
    (u := 51) (by norm_num) (by norm_num) J (1/2) (by norm_num)
  have he := Filter.eventually_comap.mp (hlead.and hpos)
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp he
  refine ⟨K+1,max 1 t,by linarith,le_max_left _ _, ?_⟩
  intro x hx z hz i j
  obtain ⟨h₁,h₂⟩ := ht x.s ((le_max_right _ _).trans hx) x rfl
  rw [← inverse_sub_const x.P x.m x.posDef x.W x.F x.jetsF (x.F 0)]
  have hi (k : ℕ) := T1_iterate_apply (F := source p) InverseInput.W
    (w := score p) (fun x z i => rfl) k x
  have hh := h₂ z hz (i,j)
  simp only [angle1, hi, G, inverseContext] at hh
  have hsum : liftInverseVector x.P x.m x.W (source p x) J z i j =
      gaussianG1 x.P x.m (source p x) z i j +
        ∑ k ∈ range J, gaussianG1 x.P x.m
          ((liftInverseVectorStep x.P x.m x.W)^[k+1] (source p x)) z i j := by
    rw [liftInverseVector, Finset.sum_range_succ']
    simp [add_comm]
  change |liftInverseVector x.P x.m x.W (source p x) J z i j - _| ≤ _
  rw [hsum, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  have hh' : |∑ k ∈ range J, gaussianG1 x.P x.m
      ((liftInverseVectorStep x.P x.m x.W)^[k+1] (source p x)) z i j| ≤
      Real.exp (-x.s / 2) := by
    convert hh using 1; ring
  calc
    _ ≤ K * x.s ^ p.r * Real.exp (-x.s / 2) + Real.exp (-x.s / 2) :=
      add_le_add (h₁ z hz i j) hh'
    _ ≤ K * x.s ^ p.r * Real.exp (-x.s / 2) +
      x.s ^ p.r * Real.exp (-x.s / 2) := by
      gcongr
      exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ x.hs)
    _ = _ := by ring

end

end SigmaModel.PinLeading
