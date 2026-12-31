module

public import YMFlow.M1.Proofs.Backstep.Poly
public import YMFlow.M1.Defs.Lemmas

/-!
# Backstep, helper: term-wise manipulations of `gaussPolyExpGen`

`P_X` keeps the terms of `P` whose links all lie in `X`, `P_{¬X}` the others. The expectation of
`P_X` depends only on the mean and the covariance on `X`; the expectation of `P` splits into those of
`P_X` and `P_{¬X}`; a term with a link whose coordinate is almost surely zero vanishes.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix

variable {N d : ℕ}

/-- All links of the tuple lie in `X`. -/
def allIn (X : Set (Link ℤ)) : ∀ l, (Fin l → Link ℤ) → Prop := fun _ es => ∀ i, es i ∈ X

theorem allIn_perm (X : Set (Link ℤ)) (l : ℕ) (σ : Equiv.Perm (Fin l)) (es : Fin l → Link ℤ) :
    allIn X l (es ∘ σ) ↔ allIn X l es := by
  constructor
  · intro h i
    have := h (σ.symm i)
    simpa using this
  · intro h i
    exact h (σ i)

theorem notAllIn_perm (X : Set (Link ℤ)) (l : ℕ) (σ : Equiv.Perm (Fin l)) (es : Fin l → Link ℤ) :
    ¬ allIn X l (es ∘ σ) ↔ ¬ allIn X l es := not_congr (allIn_perm X l σ es)

/-- `P_X`: the terms of `P` with all links in `X`. -/
def PX (P : Poly N d) (X : Set (Link ℤ)) : Poly N d := polyRestr P (allIn X) (allIn_perm X)

/-- `P_{¬X}`: the terms of `P` with a link outside `X`. -/
def PnX (P : Poly N d) (X : Set (Link ℤ)) : Poly N d :=
  polyRestr P (fun l es => ¬ allIn X l es) (notAllIn_perm X)

theorem PX_coef_of (P : Poly N d) (X : Set (Link ℤ)) {l : ℕ} {es : Fin l → Link ℤ}
    (h : allIn X l es) : (PX P X).coef l es = P.coef l es := polyRestr_coef_of P _ _ h

theorem PX_coef_of_not (P : Poly N d) (X : Set (Link ℤ)) {l : ℕ} {es : Fin l → Link ℤ}
    (h : ¬ allIn X l es) : (PX P X).coef l es = 0 := polyRestr_coef_of_not P _ _ h

theorem PnX_coef_of (P : Poly N d) (X : Set (Link ℤ)) {l : ℕ} {es : Fin l → Link ℤ}
    (h : ¬ allIn X l es) : (PnX P X).coef l es = P.coef l es := polyRestr_coef_of P _ _ h

theorem PnX_coef_of_not (P : Poly N d) (X : Set (Link ℤ)) {l : ℕ} {es : Fin l → Link ℤ}
    (h : allIn X l es) : (PnX P X).coef l es = 0 := polyRestr_coef_of_not P _ _ (not_not.2 h)

theorem PX_coef_out (P : Poly N d) (X : Set (Link ℤ)) {l : ℕ} {es : Fin l → Link ℤ}
    (h : ∃ i, es i ∉ X) : (PX P X).coef l es = 0 := by
  obtain ⟨i, hi⟩ := h
  exact polyRestr_coef_of_not P _ _ fun h' => hi (h' i)

theorem gaussTermGen_zero (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) (μ : Field ℤ (Lie N))
    {l : ℕ} (es : Fin l → Link ℤ) : gaussTermGen Γ μ es 0 = 0 := by
  simp [gaussTermGen]

theorem gaussTermGen_congr {Γ Γ' : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} {μ μ' : Field ℤ (Lie N)}
    {l : ℕ} (es : Fin l → Link ℤ) (h1 : ∀ i, μ (es i) = μ' (es i))
    (h2 : covMatGen Γ es = covMatGen Γ' es)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    gaussTermGen Γ μ es F = gaussTermGen Γ' μ' es F := by
  unfold gaussTermGen
  rw [h2]
  simp_rw [h1]

/-- The expectation of `P_X` depends only on the mean and the covariance on `X`. -/
theorem gaussPolyExpGen_PX_congr (P : Poly N d) (X : Set (Link ℤ))
    {Γ Γ' : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} {μ μ' : Field ℤ (Lie N)}
    (hμ : ∀ e ∈ X, μ e = μ' e) (hΓ : ∀ q q', q.1 ∈ X → q'.1 ∈ X → Γ q q' = Γ' q q') :
    gaussPolyExpGen (PX P X) μ Γ = gaussPolyExpGen (PX P X) μ' Γ' := by
  unfold gaussPolyExpGen
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun es => ?_
  by_cases h : allIn X l es
  · refine gaussTermGen_congr es (fun i => hμ _ (h i)) ?_ _
    ext p q
    exact hΓ _ _ (h p.1) (h q.1)
  · rw [PX_coef_of_not P X h, gaussTermGen_zero, gaussTermGen_zero]

theorem abs_gaussTermGen_le (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) (μ : Field ℤ (Lie N))
    {l : ℕ} (es : Fin l → Link ℤ) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    |gaussTermGen Γ μ es F| ≤ ∫ x, |F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a)|
      ∂(multivariateGaussian 0 (covMatGen Γ es)) :=
  abs_integral_le_integral_abs

theorem summable_term {P : Poly N d} {μ : Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hP : GaussPolyAbsConv P μ Γ) {l : ℕ}
    (hl : l ∈ Finset.range (d + 1)) :
    Summable fun es : Fin l → Link ℤ => gaussTermGen Γ μ es (P.coef l es) :=
  Summable.of_norm_bounded (hP l hl).2 fun es => by
    rw [Real.norm_eq_abs]
    exact abs_gaussTermGen_le Γ μ es _

/-- `E[P(X)] = E[P_X(X)] + E[P_{¬X}(X)]`. -/
theorem gaussPolyExpGen_split (P : Poly N d) (X : Set (Link ℤ)) {μ : Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (h1 : GaussPolyAbsConv (PX P X) μ Γ)
    (h2 : GaussPolyAbsConv (PnX P X) μ Γ) :
    gaussPolyExpGen P μ Γ = gaussPolyExpGen (PX P X) μ Γ + gaussPolyExpGen (PnX P X) μ Γ := by
  unfold gaussPolyExpGen
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← (summable_term h1 hl).tsum_add (summable_term h2 hl)]
  refine tsum_congr fun es => ?_
  by_cases h : allIn X l es
  · rw [PX_coef_of P X h, PnX_coef_of_not P X h, gaussTermGen_zero, add_zero]
  · rw [PX_coef_of_not P X h, PnX_coef_of P X h, gaussTermGen_zero, zero_add]

/-- A term with a link whose mean and variance vanish is zero. -/
theorem gaussTermGen_vanish {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} {μ : Field ℤ (Lie N)}
    {l : ℕ} (es : Fin l → Link ℤ) (hS : (covMatGen Γ es).PosSemidef) (i : Fin l)
    (hμ : μ (es i) = 0) (hΓ : ∀ a, Γ (es i, a) (es i, a) = 0)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    gaussTermGen Γ μ es F = 0 := by
  classical
  have hcoord : ∀ a : LieIdx N,
      ∀ᵐ x ∂(multivariateGaussian 0 (covMatGen Γ es)), x (i, a) = 0 := by
    intro a
    let B : Matrix Unit (Fin l × LieIdx N) ℝ := fun _ q => if q = (i, a) then 1 else 0
    have hB : B * covMatGen Γ es * Bᵀ = 0 := by
      ext u v
      simp [B, Matrix.mul_apply, covMatGen, hΓ a]
    have hset : MeasurableSet {y : EuclideanSpace ℝ Unit | y () = 0} :=
      measurableSet_eq_fun (PiLp.continuous_apply 2 _ ()).measurable measurable_const
    have h1 : ∀ᵐ y ∂(multivariateGaussian 0 (B * covMatGen Γ es * Bᵀ)), y () = 0 := by
      rw [hB, multivariateGaussian_zero]
      exact (ae_dirac_iff hset).2 (by simp)
    rw [← map_matCLM_multivariateGaussian hS,
      ae_map_iff (matCLM B).continuous.measurable.aemeasurable hset] at h1
    filter_upwards [h1] with x hx
    simpa [matCLM_apply, B, Matrix.mulVec, dotProduct] using hx
  have hall : ∀ᵐ x ∂(multivariateGaussian 0 (covMatGen Γ es)), ∀ a, x (i, a) = 0 :=
    ae_all_iff.2 hcoord
  unfold gaussTermGen
  rw [← integral_zero (EuclideanSpace ℝ (Fin l × LieIdx N)) ℝ]
  refine integral_congr_ae ?_
  filter_upwards [hall] with x hx
  refine F.map_coord_zero i ?_
  simp [hμ, hx]

/-- If the links of `H` outside `X ⊆ H` carry a vanishing coordinate, then `E[P_{¬X}] = E[P_{¬H}]`. -/
theorem gaussPolyExpGen_PnX_eq (P : Poly N d) {X H T : Set (Link ℤ)} (hXH : X ⊆ H)
    (hT : ∀ e ∈ H, e ∉ X → e ∈ T) {μ : Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (hvan : ∀ l (es : Fin l → Link ℤ) (i : Fin l), es i ∈ T →
      ∀ F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ, gaussTermGen Γ μ es F = 0) :
    gaussPolyExpGen (PnX P X) μ Γ = gaussPolyExpGen (PnX P H) μ Γ := by
  unfold gaussPolyExpGen
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun es => ?_
  by_cases hH : allIn H l es
  · rw [PnX_coef_of_not P H hH, gaussTermGen_zero]
    by_cases hX : allIn X l es
    · rw [PnX_coef_of_not P X hX, gaussTermGen_zero]
    · have : ∃ i, es i ∉ X := by
        by_contra hc
        push Not at hc
        exact hX hc
      obtain ⟨i, hi⟩ := this
      exact hvan l es i (hT _ (hH i) hi) _
  · have hX : ¬ allIn X l es := fun h => hH fun i => hXH (h i)
    rw [PnX_coef_of P H hH, PnX_coef_of P X hX]

end YMFlow.M1.Backstep
