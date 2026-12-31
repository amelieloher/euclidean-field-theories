module

public import SigmaModel.Proofs.Cal.PosteriorStep.Steps
public import SigmaModel.Proofs.Hist.Log.Tools

/-!
# The margins of an observation step, for `CalPosteriorStep` (P2:L4693–4699)

The agreement takes half of the radius for the histories and half for the residual fields. The
covariance takes a quarter of the separation for the locality of the history means and for the
conditioning of the residual field.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPosteriorStep

open Compact Hist Cal CalReverseMGF

/-- The form of the bounds of `CalPosteriorStep`. -/
theorem le_bound {C₀ C b y z c c' x : ℝ} {k P : ℕ} (hC₀ : 0 ≤ C₀) (hC : C₀ ≤ C) (hb : 1 ≤ b)
    (hk : k ≤ P) (hP : P ≠ 0) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : 1 ≤ z) (hc : c ≤ c')
    (hx : 0 ≤ x) :
    C₀ * b^k * y * Real.exp (-c'*x) ≤ C * b^P * z^P * Real.exp (-c*x) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hC0 : 0 ≤ C := hC₀.trans hC
  refine mul_le_mul (mul_le_mul (mul_le_mul hC (pow_le_pow_right₀ hb hk) (pow_nonneg hb0 _) hC0)
    (hyz.trans (le_self_pow₀ hz hP)) hy (mul_nonneg hC0 (pow_nonneg hb0 _)))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hC0 (pow_nonneg hb0 _)) (pow_nonneg hz0 _))
  nlinarith

/-- A square is absorbed by an exponential. -/
theorem square_le_exp {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ l : ℕ, (2*(l : ℝ)+1)^2 * Real.exp (-c*l) ≤ K * Real.exp (-(c/2)*l) := by
  obtain ⟨K, hK, h⟩ := HistLog.square_exp (c := c/2) (by positivity)
  refine ⟨max K 1, lt_max_of_lt_right one_pos, fun l => ?_⟩
  have hl : (2*(l : ℝ)+1)^2 ≤ max K 1 * Real.exp (c/2*l) := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · simp [h0]
    · have h1 := h l h0
      have h2 : (2*(l : ℝ)+1)^2 ≤ 9 * (2*(l : ℝ)+1)^2 := by nlinarith [sq_nonneg (2*(l : ℝ)+1)]
      exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have he : Real.exp (c/2*l) * Real.exp (-c*l) = Real.exp (-(c/2)*l) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (2*(l : ℝ)+1)^2 * Real.exp (-c*l)
      ≤ max K 1 * Real.exp (c/2*l) * Real.exp (-c*l) :=
        mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = max K 1 * Real.exp (-(c/2)*l) := by rw [mul_assoc, he]

/-- An exponential at a fraction of a distance. -/
theorem exp_fraction {a w x y e : ℝ} (hw : 0 ≤ w) (hwa : w ≤ a) (hy : 0 ≤ y) {m : ℝ}
    (hm : 0 < m) (hxy : x ≤ m*y + e) :
    Real.exp (-a*y) ≤ Real.exp (w*e/m) * Real.exp (-(w/m)*x) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : w/m*x ≤ w/m*(m*y+e) := mul_le_mul_of_nonneg_left hxy (by positivity)
  have h2 : w/m*(m*y+e) = w*y + w*e/m := by field_simp
  have h3 : w*y ≤ a*y := mul_le_mul_of_nonneg_right hwa hy
  linarith

/-- The number of sites of a neighbourhood times an exponential in its radius. -/
theorem card_exp_le {R : ℕ} [NeZero R] (A : Finset (Site R R)) (l : ℕ) {c K : ℝ}
    (hK : (2*(l : ℝ)+1)^2 * Real.exp (-c*l) ≤ K * Real.exp (-(c/2)*l)) :
    ((Compact.neighbourhood A l).card : ℝ) * Real.exp (-c*l) ≤
      A.card * (K * Real.exp (-(c/2)*l)) := by
  have h : ((Compact.neighbourhood A l).card : ℝ) ≤ A.card * (2*(l : ℝ)+1)^2 := by
    exact_mod_cast HistLog.card_neighbourhood_le A l
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)

theorem subset_nbhd {R : ℕ} [NeZero R] (A : Finset (Site R R)) (l : ℕ) :
    A ⊆ Compact.neighbourhood A l := fun x hx =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, by simp [siteDist]⟩

theorem nbhd_nbhd {R : ℕ} [NeZero R] (A : Finset (Site R R)) (l m r : ℕ) (h : l + m ≤ r) :
    Compact.neighbourhood (Compact.neighbourhood A l) m ⊆ Compact.neighbourhood A r := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨z, hz, hyz⟩ := (Finset.mem_filter.mp hy).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, ?_⟩
  have := Bg.PathGeometry.dist_triangle x y z
  omega

/-- Blocks within `l` of `B` are farther than `l` from the blocks within `l` of `A`, when `3l`
is less than the distance of `A` and `B`. -/
theorem notMem_nbhd_of_far {R : ℕ} [NeZero R] (A B : Finset (Site R R)) (l : ℕ)
    (h : 3*l < Hist.setDistance A B) :
    ∀ y ∈ Compact.neighbourhood B l,
      y ∉ Compact.neighbourhood (Compact.neighbourhood A l) l := by
  intro y hyB hyA
  obtain ⟨b, hb, hyb⟩ := (Finset.mem_filter.mp hyB).2
  obtain ⟨a, ha, hya⟩ := (Finset.mem_filter.mp
    (nbhd_nbhd A l l (2*l) (by omega) hyA)).2
  have hne : (A ×ˢ B).Nonempty := ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
  have hd : Hist.setDistance A B ≤ siteDist a b := by
    unfold Hist.setDistance
    rw [dite_eq_left hne]
    exact Finset.inf'_le (fun xy : Site R R × Site R R => siteDist xy.1 xy.2)
      (Finset.mem_product.mpr (show (a, b).1 ∈ A ∧ (a, b).2 ∈ B from ⟨ha, hb⟩))
  have h3 := Bg.PathGeometry.dist_triangle a y b
  rw [Bg.PathGeometry.dist_comm a y] at h3
  omega

section Level

variable {g : Grid} [LinearOrder g.TestLabel] {n : ℕ} {d : StepData g.X g.Y g.Y g.TestLabel n}
  {E v τ : ℝ}

/-- Agreement of an observation step: half of the radius for the histories, half for the residual
fields. -/
theorem level_agree_bound (F : HistoryFacts d E v) (hblock : d.block = g.index)
    (hobs : d.obsBlock = id) (hchart : d.chart = {r | r.1 ∈ chart τ}) (hE : 0 ≤ E) (hv : 0 < v)
    (res res' : Measure (Config g.X n)) [IsProbabilityMeasure res] [IsProbabilityMeasure res']
    (hres : ∀ᵐ q ∂res, q ∈ chart τ) (hres' : ∀ᵐ q ∂res', q ∈ chart τ)
    (V V' : Config g.Y n) (A : Finset g.Y) (hA : A.Nonempty) (radius : ℕ)
    (hVV : ∀ y ∈ Compact.neighbourhood A radius, V y = V' y) {T c K : ℝ} (hT : 0 ≤ T)
    (hc : 0 < c) (hK : 0 ≤ K)
    (hsq : ∀ l : ℕ, (2*(l : ℝ)+1)^2 * Real.exp (-c*l) ≤ K * Real.exp (-(c/2)*l))
    (htv : ∀ (A' : Finset g.Y) (l : ℕ), A'.Nonempty →
      (∀ y ∈ Compact.neighbourhood A' l, V y = V' y) →
      (Bg.tv (res.map fun q => fun x : freeSites g A' => q x.val)
        (res'.map fun q => fun x : freeSites g A' => q x.val)).toReal ≤
          T * A'.card * Real.exp (-c*l))
    (f : Config g.X n → ℝ) (hf : Measurable f) (hf1 : ∀ q, |f q| ≤ 1)
    (hfl : ∀ q q', Set.EqOn q q' (blockSites g A) → f q = f q') :
    |(∫ q, f q ∂stepLaw d res V) - ∫ q, f q ∂stepLaw d res' V'| ≤
      (E + 2*T*K) * Real.exp (min v (c/2)/2) * A.card *
        Real.exp (-(min v (c/2)/2)*radius) := by
  set w := min v (c/2) with hw
  have hw0 : 0 < w := lt_min hv (by positivity)
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  set l := radius/2 with hl
  have hVVl : ∀ y ∈ Compact.neighbourhood A l, V y = V' y := fun y hy =>
    hVV y (nbhd_nbhd A l 0 radius (by omega) (subset_nbhd _ 0 hy))
  have h1 := level_agree F hblock hobs hchart hE res res' hres hres' V V' A hA f hf hf1 hfl l hVVl
  have h2 := htv (Compact.neighbourhood A l) l (hA.mono (subset_nbhd _ _))
    (fun y hy => hVV y (nbhd_nbhd A l l radius (by omega) hy))
  refine h1.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 zero_le_two)).trans ?_)
  have hlx : (radius : ℝ) ≤ 2*(l : ℝ) + 1 := by
    have : radius ≤ 2*l+1 := by omega
    exact_mod_cast this
  set e := Real.exp (w/2) * Real.exp (-(w/2)*radius) with he
  have hex : ∀ a, w ≤ a → Real.exp (-a*l) ≤ e := fun a ha => by
    have h := exp_fraction hw0.le ha (Nat.cast_nonneg l) two_pos hlx
    rwa [mul_one] at h
  have t1 : E * A.card * Real.exp (-v*l) ≤ E * A.card * e :=
    mul_le_mul_of_nonneg_left (hex v (min_le_left _ _)) (mul_nonneg hE hA0)
  have t2 : ((Compact.neighbourhood A l).card : ℝ) * Real.exp (-c*l) ≤ A.card * (K * e) :=
    (card_exp_le A l (hsq l)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hex _ (min_le_right _ _)) hK) hA0)
  have t3 := mul_le_mul_of_nonneg_left t2 hT
  have heq : (E + 2*T*K) * Real.exp (w/2) * A.card * Real.exp (-(w/2)*radius) =
      E * A.card * e + 2 * (T * (A.card * (K * e))) := by
    rw [he]; ring
  rw [heq]
  refine add_le_add t1 (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [mul_assoc]
  exact t3

/-- Covariance of an observation step for separated tests. -/
theorem level_cov_bound (F : HistoryFacts d E v) (hblock : d.block = g.index)
    (hchart : d.chart = {r | r.1 ∈ chart τ}) (hE : 0 ≤ E) (hv : 0 < v)
    (res : Measure (Config g.X n)) [IsProbabilityMeasure res]
    (V : Config g.Y n) (z : Config g.X n) (σ : ℝ) (hadm : ∀ᵐ q ∂res, Admissible z σ q)
    (hmargin : ∀ q, Admissible z σ q → q ∈ chart τ)
    (A B : Finset g.Y) (hA : A.Nonempty) (hB : B.Nonempty)
    (hpos : 0 < Hist.setDistance A B) {M c K : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hK : 0 ≤ K)
    (hsq : ∀ l : ℕ, (2*(l : ℝ)+1)^2 * Real.exp (-c*l) ≤ K * Real.exp (-(c/2)*l))
    (hcov : ∀ l : ℕ, 3*l < Hist.setDistance A B → ∀ F G : Config g.X n → ℝ,
      Measurable F → (∀ q, |F q| ≤ 1) → Measurable G → (∀ q, |G q| ≤ 1) →
      (∀ q q', (∀ x, g.index x ∈ Compact.neighbourhood A l → q x = q' x) → F q = F q') →
      (∀ q q', (∀ x, g.index x ∈ Compact.neighbourhood B l → q x = q' x) → G q = G q') →
      |(∫ q, F q * G q ∂res) - (∫ q, F q ∂res) * ∫ q, G q ∂res| ≤
        M * (Compact.neighbourhood A l).card * Real.exp (-c*l))
    (f h : Config g.X n → ℝ) (hf : Measurable f) (hf1 : ∀ q, |f q| ≤ 1)
    (hh : Measurable h) (hh1 : ∀ q, |h q| ≤ 1)
    (hfl : ∀ q q', Set.EqOn q q' (blockSites g A) → f q = f q')
    (hhl : ∀ q q', Set.EqOn q q' (blockSites g B) → h q = h q') :
    |(∫ q, f q * h q ∂stepLaw d res V) -
        (∫ q, f q ∂stepLaw d res V) * ∫ q, h q ∂stepLaw d res V| ≤
      (3*E + M*K) * Real.exp (min v (c/2)*3/4) * ((A.card : ℝ)+B.card) *
        Real.exp (-(min v (c/2)/4)*Hist.setDistance A B) := by
  set w := min v (c/2) with hw
  have hw0 : 0 < w := lt_min hv (by positivity)
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  set d0 := Hist.setDistance A B with hd0
  set l := d0/4 with hl
  have h3l : 3*l < d0 := by omega
  have h1 := level_cov F hblock hchart res V z σ hadm hmargin A B hA hB f h hf hf1 hh hh1 hfl
    hhl l (hcov l h3l)
  refine h1.trans ?_
  rw [← hd0]
  have hd4 : (d0 : ℝ) ≤ 4*(l : ℝ) + 3 := by
    have : d0 ≤ 4*l+3 := by omega
    exact_mod_cast this
  set e := Real.exp (w*3/4) * Real.exp (-(w/4)*d0) with he
  have he0 : 0 ≤ e := by positivity
  have hex : ∀ a, w ≤ a → Real.exp (-a*l) ≤ e := fun a ha =>
    exp_fraction hw0.le ha (Nat.cast_nonneg l) four_pos hd4
  have hex0 : Real.exp (-v*d0) ≤ e := by
    have hld : (l : ℝ) ≤ d0 := by exact_mod_cast Nat.div_le_self d0 4
    refine le_trans (Real.exp_le_exp.mpr ?_) (hex v (min_le_left _ _))
    have := mul_le_mul_of_nonneg_left hld hv.le
    linarith
  have t1 : E * A.card * Real.exp (-v*d0) ≤ E * A.card * e :=
    mul_le_mul_of_nonneg_left hex0 (mul_nonneg hE hA0)
  have t2 : E * A.card * Real.exp (-v*l) ≤ E * A.card * e :=
    mul_le_mul_of_nonneg_left (hex v (min_le_left _ _)) (mul_nonneg hE hA0)
  have t3 : E * B.card * Real.exp (-v*l) ≤ E * B.card * e :=
    mul_le_mul_of_nonneg_left (hex v (min_le_left _ _)) (mul_nonneg hE hB0)
  have t4 : M * (Compact.neighbourhood A l).card * Real.exp (-c*l) ≤ M * (A.card * (K * e)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    exact (card_exp_le A l (hsq l)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hex _ (min_le_right _ _)) hK) hA0)
  have heq : (3*E + M*K) * Real.exp (w*3/4) * ((A.card : ℝ)+B.card) * Real.exp (-(w/4)*d0) =
      (3*E + M*K) * ((A.card : ℝ)+B.card) * e := by
    rw [he]; ring
  rw [heq]
  have m1 : 0 ≤ E * B.card * e := mul_nonneg (mul_nonneg hE hB0) he0
  have m2 : 0 ≤ M * K * B.card * e := mul_nonneg (mul_nonneg (mul_nonneg hM hK) hB0) he0
  linear_combination t1 + 2*t2 + 2*t3 + t4 + m1 + m2

/-- Covariance of an observation step for any two tests bounded by one. -/
theorem level_cov_le_two (F : HistoryFacts d E v) (res : Measure (Config g.X n))
    [IsProbabilityMeasure res] (V : Config g.Y n)
    (f h : Config g.X n → ℝ) (hf : Measurable f) (hf1 : ∀ q, |f q| ≤ 1)
    (hh : Measurable h) (hh1 : ∀ q, |h q| ≤ 1) :
    |(∫ q, f q * h q ∂stepLaw d res V) -
        (∫ q, f q ∂stepLaw d res V) * ∫ q, h q ∂stepLaw d res V| ≤ 2 := by
  have hw : ∀ r ∉ d.chart, ∀ γ, d.weight ∅ r γ = 0 := fun r hr γ => by
    unfold StepData.weight
    exact ite_eq_right fun h => hr h.1
  have hone : ∀ H : Config g.X n → ℝ, Measurable H → (∀ q, |H q| ≤ 1) →
      |∫ q, H q ∂stepLaw d res V| ≤ 1 := by
    intro H hH hH1
    obtain ⟨-, h1, heq⟩ := stepLaw_facts F res V hw H hH hH1
    rw [heq]
    exact abs_integral_le_one h1
  have h4 := hone (fun q => f q * h q) (hf.mul hh) fun q => abs_mul_le_one (hf1 q) (hh1 q)
  have h5 := abs_mul_le_one (hone f hf hf1) (hone h hh hh1)
  exact (abs_sub _ _).trans ((add_le_add h4 h5).trans_eq one_add_one_eq_two)

end Level

end SigmaModel.CalPosteriorStep
