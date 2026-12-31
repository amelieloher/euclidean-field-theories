module

public import SigmaModel.Proofs.Cal.HistoryMGF.Balance
public import SigmaModel.Proofs.Cal.HistoryMGF.WordEnvelope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The tilted covariance estimate for CalHistoryMGF (P2:L4762–4766) -/

public section

open MeasureTheory

namespace SigmaModel.CalHistoryMGF

open Compact Hist HistoryInverseEnergy

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {v : State X Y n}
  {A : Fin m → Finset (Site R R)} {mult : ℕ} {c : ℝ}

/-- The strength bound on the rates and footprint sizes, and the window multiplicity. -/
structure WindowRateBounds (d : StepData X Y (Site R R) J n) (E : Set d.Word) (v : State X Y n)
    (A : Fin m → Finset (Site R R)) (mult : ℕ) (c : ℝ) : Prop where
  rate_le : ∀ γ g, d.rate E v γ g ≤ Real.exp (-2 * c * d.b * g.1.count)
  size_le : ∀ g : d.Word, g.IsHistory d.cap → (g.sites.card : ℝ) ≤ c * d.b * g.1.count / 2
  multiplicity : ∀ x, (Finset.univ.filter fun a => x ∈ A a).card ≤ mult

/-- Tilting by a sum of bounded tests costs at most one exponential in the footprint size. -/
private theorem exp_diff_le {x y t N : ℝ} (hN : 0 ≤ N) (hxy : |y - x| ≤ 2 * N) :
    |Real.exp (t * y) - Real.exp (t * x)| ≤
      2 * |t| * N * Real.exp (t * x) * Real.exp (2 * |t| * N) := by
  have h : |t * (y - x)| ≤ 2 * |t| * N := by
    rw [abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hxy (abs_nonneg t)]
  rw [show t * y = t * x + t * (y - x) by ring, Real.exp_add, ← mul_sub_one, abs_mul,
    abs_of_nonneg (Real.exp_nonneg (t * x))]
  let U := 2 * |t| * N
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hnorm : |Real.exp (t * (y - x)) - 1| ≤ Real.exp U * |t * (y - x)| := by
    have hmem : t * (y - x) ∈ Set.Icc (-U) U := abs_le.mp h
    have hzero : (0 : ℝ) ∈ Set.Icc (-U) U := ⟨neg_nonpos.mpr hU, hU⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp) (C := Real.exp U)
      (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]; exact hz.2)
      (convex_Icc (-U) U) hzero hmem
    simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using hm
  calc
    _ ≤ Real.exp (t * x) * (Real.exp U * |t * (y - x)|) :=
      mul_le_mul_of_nonneg_left hnorm (Real.exp_nonneg _)
    _ ≤ Real.exp (t * x) * (Real.exp U * U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ = _ := by dsimp [U]; ring

private theorem absorb_footprint {s H B t : ℝ}
    (hsB : 2 * s ≤ B) (ht : 2 * |t| * H ≤ s) :
    Real.exp (-2 * B) * s * Real.exp (2 * |t| * H) ≤ Real.exp (-B) := by
  calc
    _ ≤ Real.exp (-2 * B) * Real.exp s * Real.exp s :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp s]) (Real.exp_nonneg _))
        (Real.exp_le_exp.mpr ht) (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem tiltedEdge_le (h : WindowRateBounds d E v A mult c)
    {F : d.Collection → ℝ} {G : d.Collection → ℂ} {t : ℝ}
    (ht : |t| ≤ (2 * (mult + 1 : ℝ))⁻¹)
    (hF : ∀ γ g, d.admits E v γ g →
      |F (Collection.insert γ g) - F γ| ≤ 2 * windowCount A g.sites)
    (hG : ∀ γ g, d.admits E v γ g → ‖edgeDiff G γ g‖ ≤ 4 * mult * g.sites.card)
    (γ : d.Collection) (g : d.Word) :
    |d.rate E v γ g * pairing
      (edgeDiff (fun η => (Real.exp (t * F η) : ℂ)) γ g) (edgeDiff G γ g)| ≤
        (8 * mult * |t| * Real.exp (t * F γ)) * windowEnvelope d c A g := by
  let s : ℝ := g.sites.card
  let N : ℝ := windowCount A g.sites
  let B := c * d.b * (g.1.count : ℝ)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hmult : (0 : ℝ) ≤ mult := Nat.cast_nonneg _
  have hfactor : 0 ≤ 8 * (mult : ℝ) * |t| * Real.exp (t * F γ) := by positivity
  by_cases ha : d.admits E v γ g
  swap
  · rw [StepData.rate, ite_eq_right ha, zero_mul, abs_zero]
    refine mul_nonneg hfactor ?_
    exact (mul_nonneg hN (Real.exp_nonneg _)).trans (windowCount_mul_decay_le c A g)
  have hn : N ≤ mult * s := by
    dsimp [N, s]
    exact_mod_cast (windowCount_le_mul (D := g.sites) h.multiplicity)
  have ht' : 2 * |t| * N ≤ s := by
    have hpos : 0 < 2 * (mult + 1 : ℝ) := by positivity
    have ht'' : |t| * (2 * (mult + 1 : ℝ)) ≤ 1 :=
      (le_div_iff₀ hpos).mp (by simpa only [one_div] using ht)
    have ht₁ : 2 * |t| * mult ≤ 1 := by nlinarith only [ht'', abs_nonneg t]
    calc
      _ ≤ 2 * |t| * ((mult : ℝ) * s) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (2 * |t| * mult) * s := by ring
      _ ≤ s := by simpa using mul_le_mul_of_nonneg_right ht₁ hs
  have hq : ‖edgeDiff (fun η => (Real.exp (t * F η) : ℂ)) γ g‖ ≤
      2 * |t| * N * Real.exp (t * F γ) * Real.exp (2 * |t| * N) := by
    rw [edgeDiff, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact exp_diff_le hN (hF γ g ha)
  have hdec : Real.exp (-2 * B) * s * Real.exp (2 * |t| * N) ≤ Real.exp (-B) :=
    absorb_footprint (by linarith only [h.size_le g ha.2.1]) ht'
  have hr : d.rate E v γ g ≤ Real.exp (-2 * B) := by
    convert h.rate_le γ g using 2
    dsimp only [B]
    ring
  rw [abs_mul, abs_of_nonneg (HistoryInverseEnergy.rate_nonneg γ g)]
  calc
    _ ≤ Real.exp (-2 * B) *
        ((2 * |t| * N * Real.exp (t * F γ) * Real.exp (2 * |t| * N)) * (4 * mult * s)) := by
      exact mul_le_mul hr ((pairing_le_norm _ _).trans
        (mul_le_mul hq (hG γ g ha) (norm_nonneg _) (by positivity))) (abs_nonneg _)
        (Real.exp_nonneg _)
    _ = (8 * mult * |t| * Real.exp (t * F γ)) *
        (N * (Real.exp (-2 * B) * s * Real.exp (2 * |t| * N))) := by ring
    _ ≤ (8 * mult * |t| * Real.exp (t * F γ)) * (N * Real.exp (-B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec hN) hfactor
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa [B, neg_mul] using windowCount_mul_decay_le (d := d) c A g) hfactor

theorem tilted_covariance_le (H : Context d E v) (hd : HistBalance.Regular d)
    (hE : MeasurableSet E) (h : WindowRateBounds d E v A mult c) (hc : 0 ≤ c) (hb : 0 ≤ d.b)
    {F : d.Collection → ℝ} (hF : BoundedMeasurable F)
    {G : d.Collection → ℂ} (hG : d.inverseEquation E v (fun γ => (F γ : ℂ)) G)
    (hFdiff : ∀ γ g, d.admits E v γ g →
      |F (Collection.insert γ g) - F γ| ≤ 2 * windowCount A g.sites)
    (hGdiff : ∀ γ g, d.admits E v γ g → ‖edgeDiff G γ g‖ ≤ 4 * mult * g.sites.card)
    {I : ℝ} (hI : (∫ g, windowEnvelope d c A g ∂wordMeasure d) ≤ I)
    {t : ℝ} (ht : |t| ≤ (2 * (mult + 1 : ℝ))⁻¹) :
    |∫ γ, (F γ - ∫ η, F η ∂d.π E v) * Real.exp (t * F γ) ∂d.π E v| ≤
      8 * mult * |t| * I * (∫ γ, Real.exp (t * F γ) ∂d.π E v) := by
  have := H.probability
  have := H.finite
  let Q γ := Real.exp (t * F γ)
  have hQ : BoundedMeasurable Q := by
    obtain ⟨M, hM⟩ := hF.bound
    refine ⟨(hF.measurable.const_mul t).exp, Real.exp (|t| * M), fun γ => ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    calc t * F γ ≤ |t * F γ| := le_abs_self _
      _ ≤ |t| * M := by
        rw [abs_mul, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM γ) (abs_nonneg _)
  have hGb : BoundedMeasurable G := by
    obtain ⟨L, _, hL⟩ := hG.2.1
    exact ⟨hG.1, L, hL⟩
  let p (z : d.Collection × d.Word) := d.rate E v z.1 z.2 *
    pairing (edgeDiff (fun γ => (Q γ : ℂ)) z.1 z.2) (edgeDiff G z.1 z.2)
  have hP : BoundedMeasurable p :=
    H.rate.mul ((bounded_edgeDiff hQ.ofReal).pairing (bounded_edgeDiff hGb))
  have hIγ (γ : d.Collection) :
      |∫ g, p (γ, g) ∂wordMeasure d| ≤ (8 * mult * |t| * Q γ) * I := by
    have hi := ((hP.abs).comp (measurable_const.prodMk measurable_id :
      Measurable (fun g : d.Word => (γ, g)))).integrable (wordMeasure d)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [Real.norm_eq_abs]
    refine (integral_mono hi ((windowEnvelope_integrable hc hb A).const_mul _)
      (tiltedEdge_le h ht hFdiff hGdiff γ)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  simp_rw [mul_comm _ (Real.exp (t * F _))]
  rw [covariance_eq_insertion H hd hE hQ hG]
  change |∫ γ, ∫ g, p (γ, g) ∂wordMeasure d ∂d.π E v| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [Real.norm_eq_abs]
  calc
    _ ≤ ∫ γ, (8 * mult * |t| * I) * Q γ ∂d.π E v :=
      integral_mono ((hP.integral_right _).abs.integrable _)
        ((hQ.integrable _).const_mul _) fun γ =>
          (hIγ γ).trans_eq (by ring)
    _ = _ := integral_const_mul _ _

end
end SigmaModel.CalHistoryMGF
