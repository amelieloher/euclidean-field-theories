module

public import SigmaModel.Proofs.Hist.Log.Tools
public import SigmaModel.Statements.Hist.Locality
public import SigmaModel.Statements.Hist.Law

/-!
# u.hist.jetfactor: factorisation of the normalised jets (P2:L2278–2287)
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist ProbabilityTheory
open scoped ContDiff ENNReal ComplexConjugate

namespace SigmaModel.HistLog

noncomputable section

/-- The two bounds for the defect of factorisation and their interpolation. -/
private theorem two_bounds {zz zA zD T₀ TA iA iD b β K e s v₀ B₁ B₂ Bc K₃ K₅ c₁ P₁ BB : ℝ}
    {Q : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hBc : 0 < Bc) (hK₃ : 0 < K₃) (hK₅ : 0 < K₅)
    (hc₁ : 0 < c₁) (hP₁ : P₁ = 2 * B₂ + B₂ ^ 2 * Bc * K₃ + 2 * B₁ * B₂ + B₂ ^ 2)
    (hBB : BB = P₁ * K₅ + B₁ + B₁ ^ 2) (hdb1 : 1 ≤ b) (hβ : β = b ^ Q) (hK : K = B₂ * β)
    (he1 : e ≤ 1) (he0 : 0 ≤ e) (he : e = Real.exp (-v₀ * s))
    (hp : b ^ (2 * Q) * Real.exp (-(c₁ / 2) * b) ≤ K₅)
    (hz : |zz| ≤ B₁ * Real.exp (-c₁ * b)) (hzA : |zA| ≤ B₁ * Real.exp (-c₁ * b))
    (hzD : |zD| ≤ B₁ * Real.exp (-c₁ * b)) (hA' : |zA - iA| ≤ K * e)
    (hD' : |zD - iD| ≤ K * e) (hT' : |zz - T₀| ≤ K * e) (h2 : |T₀ - TA| ≤ K * e)
    (h3 : |TA - iA * iD| ≤ K ^ 2 * Bc * K₃ * e) :
    |zz - zA * zD| ≤ BB * Real.exp (-(c₁ / 4) * b - v₀ / 2 * s) := by
  have hdb : 0 < b := by linarith
  have hP₁0 : 0 < P₁ := by rw [hP₁]; positivity
  have hBB0 : 0 < BB := by rw [hBB]; positivity
  have hβ1 : 1 ≤ β := by rw [hβ]; exact one_le_pow₀ hdb1
  have hK0 : 0 < K := by rw [hK]; positivity
  have hexpb : Real.exp (-c₁ * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hc₁, hdb1])
  have hzA1 : |zA| ≤ B₁ := hzA.trans (mul_le_of_le_one_right hB₁.le hexpb)
  have hzD1 : |zD| ≤ B₁ := hzD.trans (mul_le_of_le_one_right hB₁.le hexpb)
  have hiA : |iA| ≤ B₁ + K := by
    have h := abs_sub_abs_le_abs_sub iA zA
    rw [abs_sub_comm] at h
    have : K * e ≤ K := mul_le_of_le_one_right hK0.le he1
    linarith
  have h4 : |iA * iD - zA * zD| ≤ (2 * B₁ + K) * (K * e) := by
    have h : iA * iD - zA * zD = -(iA * (zD - iD)) - (zA - iA) * zD := by ring
    rw [h]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    have e1 := mul_le_mul hiA hD' (abs_nonneg _) (by positivity)
    have e2 := mul_le_mul hA' hzD1 (abs_nonneg _) (by positivity)
    linarith
  -- the spatial bound
  have hx1 : |zz - zA * zD| ≤ P₁ * b ^ (2 * Q) * e := by
    have hsum : |zz - zA * zD| ≤
        K * e + K * e + K ^ 2 * Bc * K₃ * e + (2 * B₁ + K) * (K * e) := by
      have h : zz - zA * zD = (zz - T₀) + (T₀ - TA) + (TA - iA * iD) +
          (iA * iD - zA * zD) := by ring
      rw [h]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hT' h2)) h3)) h4)
    refine hsum.trans ?_
    have hβ2 : b ^ (2 * Q) = β ^ 2 := by rw [hβ, ← pow_mul, mul_comm]
    have hββ : β ≤ β ^ 2 := le_self_pow₀ hβ1 two_ne_zero
    have hsplit : K * e + K * e + K ^ 2 * Bc * K₃ * e + (2 * B₁ + K) * (K * e) =
        ((2 * B₂ + 2 * B₁ * B₂) * β + (B₂ ^ 2 * Bc * K₃ + B₂ ^ 2) * β ^ 2) * e := by
      rw [hK]; ring
    rw [hsplit, hβ2, hP₁]
    apply mul_le_mul_of_nonneg_right _ he0
    have := mul_le_mul_of_nonneg_left hββ (by positivity : 0 ≤ 2 * B₂ + 2 * B₁ * B₂)
    nlinarith only [this]
  have hx1' : |zz - zA * zD| ≤ BB * Real.exp (-(v₀ * s - c₁ / 2 * b)) := by
    have hpb : b ^ (2 * Q) ≤ K₅ * Real.exp (c₁ / 2 * b) := by
      have h1 : Real.exp (-(c₁ / 2) * b) * Real.exp (c₁ / 2 * b) = 1 := by
        rw [← Real.exp_add]; simp
      calc b ^ (2 * Q) = b ^ (2 * Q) * Real.exp (-(c₁ / 2) * b) *
            Real.exp (c₁ / 2 * b) := by rw [mul_assoc, h1, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    have hsplit : Real.exp (-(v₀ * s - c₁ / 2 * b)) = Real.exp (c₁ / 2 * b) * e := by
      rw [he, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc |zz - zA * zD| ≤ P₁ * b ^ (2 * Q) * e := hx1
      _ ≤ P₁ * (K₅ * Real.exp (c₁ / 2 * b)) * e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpb hP₁0.le) he0
      _ = (P₁ * K₅) * (Real.exp (c₁ / 2 * b) * e) := by ring
      _ ≤ BB * (Real.exp (c₁ / 2 * b) * e) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.exp_pos _).le he0)
          rw [hBB]; linarith only [sq_nonneg B₁, hB₁]
  have hx2 : |zz - zA * zD| ≤ BB * Real.exp (-(c₁ * b)) := by
    have h := mul_le_mul hzA1 hzD (abs_nonneg _) hB₁.le
    calc |zz - zA * zD| ≤ |zz| + |zA * zD| := abs_sub _ _
      _ ≤ B₁ * Real.exp (-c₁ * b) + B₁ * (B₁ * Real.exp (-c₁ * b)) := by
          rw [abs_mul]; exact add_le_add hz h
      _ = (B₁ + B₁ ^ 2) * Real.exp (-(c₁ * b)) := by rw [neg_mul]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hBB]; linarith only [mul_pos hP₁0 hK₅]
  refine (interpolate hBB0.le hx1' hx2 (abs_nonneg _)).trans (le_of_eq ?_)
  congr 2
  ring

section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n) (E : Set d.Word) (r : State X Y n)

omit [DecidableEq X] [DecidableEq Y] in
/-- Covariance of two short tests on separated neighbourhoods. -/
private theorem cov_short [IsProbabilityMeasure (d.π E r)] {A D : Finset (Site R R)}
    (hA : A.Nonempty) (hD : D.Nonempty) (h9 : A.card ≤ 9) {s : ℕ}
    (hdist : 10 * s ≤ setDistance A D) {TA TD : d.Collection → ℝ}
    (hAm : Measurable TA) (hDm : Measurable TD)
    (hAl : ∀ γ, TA γ = TA (localRestriction d (Compact.neighbourhood A s) γ))
    (hDl : ∀ γ, TD γ = TD (localRestriction d (Compact.neighbourhood D s) γ))
    {K Bc cc vc v₀ K₃ : ℝ} (hAG : ∀ γ, |TA γ| ≤ K * Real.exp (vc / 2 * s))
    (hDG : ∀ γ, |TD γ| ≤ K * Real.exp (vc / 2 * s)) (hK0 : 0 < K) (hBc : 0 < Bc)
    (hcc : 0 ≤ cc) (hdb : 0 ≤ d.b) (hvc : 0 < vc) (hv₀ : v₀ ≤ vc)
    (hsq : 9 * (2 * (s : ℝ) + 1) ^ 2 ≤ K₃ * Real.exp (vc * s)) (h1s : 1 ≤ s)
    (hCov : ∀ A D : Finset (Site R R), A.Nonempty → D.Nonempty →
      ∀ F G : d.Collection → ℂ, localTest d A F → localTest d D G →
        (∀ γ, ‖F γ‖ ≤ 1) → (∀ γ, ‖G γ‖ ≤ 1) →
        ‖histCov (d.π E r) F G‖ ≤
          Bc * A.card * Real.exp (-cc * d.b - vc * setDistance A D)) :
    |(∫ γ, TA γ * TD γ ∂d.π E r) - (∫ γ, TA γ ∂d.π E r) * ∫ γ, TD γ ∂d.π E r| ≤
      K ^ 2 * Bc * K₃ * Real.exp (-v₀ * s) := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set G := K * Real.exp (vc / 2 * s) with hG
  have hG0 : 0 < G := by positivity
  have hloc : ∀ {A : Finset (Site R R)} {F : d.Collection → ℝ}, Measurable F →
      (∀ γ, F γ = F (localRestriction d A γ)) →
      localTest d A (fun γ => ((F γ / G : ℝ) : ℂ)) := fun hF hFl =>
    ⟨Complex.measurable_ofReal.comp (hF.div_const G), fun γ =>
      congrArg (fun x : ℝ => ((x / G : ℝ) : ℂ)) (hFl γ)⟩
  have hunit : ∀ {F : d.Collection → ℝ}, (∀ γ, |F γ| ≤ G) →
      ∀ γ, ‖((F γ / G : ℝ) : ℂ)‖ ≤ 1 := fun hF γ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hG0, div_le_one hG0]
    exact hF γ
  have key := cov_scaled hAm hDm hG0
    (hCov (Compact.neighbourhood A s) (Compact.neighbourhood D s)
      (nonempty_neighbourhood hA s) (nonempty_neighbourhood hD s) _ _
      (hloc hAm hAl) (hloc hDm hDl) (hunit hAG) (hunit hDG)) hAG hDG
  refine key.trans ?_
  have hcard : ((Compact.neighbourhood A s).card : ℝ) ≤ K₃ * Real.exp (vc * s) := by
    refine le_trans ?_ hsq
    have := (card_neighbourhood_le A s).trans (Nat.mul_le_mul_right _ h9)
    exact_mod_cast this
  have hd8 : 8 * (s : ℝ) ≤ setDistance (Compact.neighbourhood A s)
      (Compact.neighbourhood D s) := by
    exact_mod_cast setDistance_neighbourhood hA hD hdist
  have hexp : Real.exp (-cc * d.b - vc * setDistance
      (Compact.neighbourhood A s) (Compact.neighbourhood D s)) ≤
      Real.exp (-(8 * vc) * s) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hd8 hvc.le
    have h2 : 0 ≤ cc * d.b := mul_nonneg hcc hdb
    linarith
  have hG2 : G ^ 2 = K ^ 2 * Real.exp (vc * s) := by
    rw [hG, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hK₃0 : 0 ≤ K₃ * Real.exp (vc * s) := le_trans (by positivity) hsq
  calc G ^ 2 * (Bc * (Compact.neighbourhood A s).card *
        Real.exp (-cc * d.b - vc * setDistance (Compact.neighbourhood A s)
          (Compact.neighbourhood D s)))
      ≤ G ^ 2 * (Bc * (K₃ * Real.exp (vc * s)) * Real.exp (-(8 * vc) * s)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hcard hBc.le) hexp (Real.exp_pos _).le
          (mul_nonneg hBc.le hK₃0)
    _ = K ^ 2 * Bc * K₃ * (Real.exp (vc * s) * Real.exp (vc * s) *
          Real.exp (-(8 * vc) * s)) := by rw [hG2]; ring
    _ ≤ K ^ 2 * Bc * K₃ * Real.exp (-v₀ * s) := by
        have hK₃ : 0 ≤ K₃ := nonneg_of_mul_nonneg_left hK₃0 (Real.exp_pos _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : v₀ * s ≤ vc * s := mul_le_mul_of_nonneg_right hv₀ hs0
        have h0 : 0 ≤ vc * s := by positivity
        linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- The defect of factorisation from the properties of the three short tests. -/
private theorem pair_bound [IsProbabilityMeasure (d.π E r)]
    (hae : ∀ᵐ γ ∂d.π E r, Collection.Valid d.cap γ) {A D : Finset (Site R R)}
    (hA : A.Nonempty) (hD : D.Nonempty) (h9 : A.card ≤ 9) {s : ℕ} (h1s : 1 ≤ s)
    (hdist : 10 * s ≤ setDistance A D) {T TA TD : d.Collection → ℝ}
    (hTm : Measurable T) (hAm : Measurable TA) (hDm : Measurable TD)
    (hAl : ∀ γ, TA γ = TA (localRestriction d (Compact.neighbourhood A s) γ))
    (hDl : ∀ γ, TD γ = TD (localRestriction d (Compact.neighbourhood D s) γ))
    {zz zA zD b β K v v₀ vc cc B₁ B₂ Bc K₃ K₅ c₁ P₁ BB : ℝ} {Q : ℕ}
    (hTG : ∀ γ, |T γ| ≤ K * Real.exp (vc / 2 * s))
    (hAG : ∀ γ, |TA γ| ≤ K * Real.exp (vc / 2 * s))
    (hDG : ∀ γ, |TD γ| ≤ K * Real.exp (vc / 2 * s))
    (hTf : ∀ γ, Collection.Valid d.cap γ → |T γ - TA γ * TD γ| ≤ K * Real.exp (-v * s))
    (hzT : |zz - ∫ γ, T γ ∂d.π E r| ≤ K * Real.exp (-v * s))
    (hzTA : |zA - ∫ γ, TA γ ∂d.π E r| ≤ K * Real.exp (-v * s))
    (hzTD : |zD - ∫ γ, TD γ ∂d.π E r| ≤ K * Real.exp (-v * s))
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hBc : 0 < Bc) (hK₃ : 0 < K₃) (hK₅ : 0 < K₅)
    (hc₁ : 0 < c₁) (hP₁ : P₁ = 2 * B₂ + B₂ ^ 2 * Bc * K₃ + 2 * B₁ * B₂ + B₂ ^ 2)
    (hBB : BB = P₁ * K₅ + B₁ + B₁ ^ 2) (hdb1 : 1 ≤ b) (hdb : b = d.b) (hβ : β = b ^ Q)
    (hK : K = B₂ * β) (hvc : 0 < vc) (hcc : 0 ≤ cc) (hv₀ : 0 < v₀) (hv₀v : v₀ ≤ v)
    (hv₀c : v₀ ≤ vc) (hp : b ^ (2 * Q) * Real.exp (-(c₁ / 2) * b) ≤ K₅)
    (hz : |zz| ≤ B₁ * Real.exp (-c₁ * b)) (hzA : |zA| ≤ B₁ * Real.exp (-c₁ * b))
    (hzD : |zD| ≤ B₁ * Real.exp (-c₁ * b))
    (hsq : 9 * (2 * (s : ℝ) + 1) ^ 2 ≤ K₃ * Real.exp (vc * s))
    (hCov : ∀ A D : Finset (Site R R), A.Nonempty → D.Nonempty →
      ∀ F G : d.Collection → ℂ, localTest d A F → localTest d D G →
        (∀ γ, ‖F γ‖ ≤ 1) → (∀ γ, ‖G γ‖ ≤ 1) →
        ‖histCov (d.π E r) F G‖ ≤
          Bc * A.card * Real.exp (-cc * d.b - vc * setDistance A D)) :
    |zz - zA * zD| ≤ BB * Real.exp (-(c₁ / 4) * b - v₀ / 2 * s) := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hK0 : 0 < K := by
    rw [hK, hβ]
    exact mul_pos hB₂ (pow_pos (by linarith) _)
  have he1 : Real.exp (-v₀ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hv₀, hs0])
  have hKe : K * Real.exp (-v * s) ≤ K * Real.exp (-v₀ * s) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hK0.le
    have : v₀ * s ≤ v * s := mul_le_mul_of_nonneg_right hv₀v hs0
    linarith
  have hG0 : 0 ≤ K * Real.exp (vc / 2 * s) := by positivity
  have hADi : Integrable (fun γ => TA γ * TD γ) (d.π E r) :=
    integrable_of_bound (G := K * Real.exp (vc / 2 * s) * (K * Real.exp (vc / 2 * s)))
      (hAm.mul hDm) fun x => by
        rw [abs_mul]
        exact mul_le_mul (hAG x) (hDG x) (abs_nonneg _) hG0
  have h2 : |(∫ γ, T γ ∂d.π E r) - ∫ γ, TA γ * TD γ ∂d.π E r| ≤
      K * Real.exp (-v₀ * s) := by
    rw [← integral_sub (integrable_of_bound hTm hTG) hADi]
    have hle : ∀ᵐ γ ∂d.π E r, ‖T γ - TA γ * TD γ‖ ≤ K * Real.exp (-v₀ * s) := by
      filter_upwards [hae] with γ hγ
      exact (hTf γ hγ).trans hKe
    simpa using norm_integral_le_of_norm_le_const hle
  have h3 := cov_short d E r hA hD h9 hdist hAm hDm hAl hDl hAG hDG hK0 hBc hcc
    (hdb ▸ le_trans zero_le_one hdb1) hvc hv₀c hsq h1s hCov
  exact two_bounds (zz := zz) (zA := zA) (zD := zD) hB₁ hB₂ hBc hK₃ hK₅ hc₁ hP₁ hBB hdb1
    hβ hK he1 (Real.exp_pos _).le rfl hp hz hzA hzD (hzTA.trans hKe) (hzTD.trans hKe)
    (hzT.trans hKe) h2 h3

omit [NeZero R] in
/-- The statement on two groups of a whole list gives it on two groups of any list. -/
private theorem of_full {m : ℕ} {s : ℕ} (bound : ℕ → ℝ)
    (hfull : ∀ m (I : Fin m → X ⊕ Y) w, admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
      ∀ A D : Finset (Fin m), A.Nonempty → D.Nonempty → Disjoint A D → A ∪ D = Finset.univ →
      10 * s ≤ setDistance (jetSites d I A) (jetSites d I D) →
      |d.normalizedJet E r I w Finset.univ -
        d.normalizedJet E r I w A * d.normalizedJet E r I w D| ≤ bound 0)
    (I : Fin m → X ⊕ Y) (w : Fin m → Amb n) (hI : admissibleJet I) (hw : ∀ i, ‖w i‖ ≤ 1)
    (A D : Finset (Fin m)) (hA : A.Nonempty) (hD : D.Nonempty) (hdisj : Disjoint A D)
    (hdist : 10 * s ≤ setDistance (jetSites d I A) (jetSites d I D)) :
    |d.normalizedJet E r I w (A ∪ D) -
      d.normalizedJet E r I w A * d.normalizedJet E r I w D| ≤ bound 0 := by
  set S := A ∪ D with hS
  have hSne : S.Nonempty := hA.mono Finset.subset_union_left
  let j := S.orderEmbOfFin rfl
  let A' : Finset (Fin S.card) := Finset.univ.filter fun i => j i ∈ A
  let D' : Finset (Fin S.card) := Finset.univ.filter fun i => j i ∈ D
  have hrange : ∀ x ∈ S, ∃ i, j i = x := by
    intro x hx
    have : x ∈ (Finset.univ : Finset (Fin S.card)).map j.toEmbedding := by
      rw [map_univ_orderEmb]; exact hx
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp this
    exact ⟨i, hi⟩
  have hmA : A'.map j.toEmbedding = A := by
    ext x
    simp only [Finset.mem_map, A', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, hi⟩ := hrange x (Finset.mem_union_left _ hx)
      exact ⟨i, by rwa [hi], hi⟩
  have hmD : D'.map j.toEmbedding = D := by
    ext x
    simp only [Finset.mem_map, D', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, hi⟩ := hrange x (Finset.mem_union_right _ hx)
      exact ⟨i, by rwa [hi], hi⟩
  have h := hfull S.card (I ∘ j) (w ∘ j) (admissible_sub hI hSne) (fun i => hw _) A' D'
    (Finset.map_nonempty.mp (by rw [hmA]; exact hA))
    (Finset.map_nonempty.mp (by rw [hmD]; exact hD))
    (by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hi).2
        (Finset.mem_filter.mp hi').2)
    (by
      ext i
      simp only [Finset.mem_union, A', D', Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Finset.mem_union.mp (Finset.orderEmbOfFin_mem S rfl i))
    (by rw [jetSites_sub, jetSites_sub, hmA, hmD]; exact hdist)
  rw [normalizedJet_univ, normalizedJet_sub, normalizedJet_sub, hmA, hmD] at h
  exact h

end

theorem _root_.SigmaModel.HistoryJetFactorization.proof_of (hNorm : HistoryNormalisation.Stmt)
    (hIns : HistoryJetInsertion.Stmt) (hSmall : HistoryInsertionSmallness.Stmt)
    (hLoc : HistoryJetLocalisation.Stmt) (hCov : HistoryLocalCovariance.Stmt) :
    HistoryJetFactorization.Stmt := by
  intro α hα
  obtain ⟨v, hv, hLoc⟩ := hLoc α hα
  obtain ⟨vc, hvc, hCov⟩ := hCov α hα
  set v₀ := min v vc with hv₀def
  have hv₀ : 0 < v₀ := lt_min hv hvc
  refine ⟨v₀ / 2, by positivity, ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨b₁, hb₁, hIns⟩ := hIns n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₁, c₁, b₂, hB₁, hc₁, hb₂, hSmall⟩ := hSmall n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₂, Q, b₃, hB₂, hQ, hb₃, hLoc⟩ := hLoc n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Bc, cc, b₄, hBc, hcc, hb₄, hCov⟩ := hCov n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨K₅, hK₅, hpoly⟩ := poly_exp (2 * Q) (c := c₁ / 2) (by positivity)
  obtain ⟨K₃, hK₃, hsq⟩ := square_exp hvc
  set P₁ := 2 * B₂ + B₂ ^ 2 * Bc * K₃ + 2 * B₁ * B₂ + B₂ ^ 2 with hP₁
  have hP₁0 : 0 < P₁ := by positivity
  set BB := P₁ * K₅ + B₁ + B₁ ^ 2 with hBB
  have hBB0 : 0 < BB := by positivity
  refine ⟨BB, c₁ / 4, max b₁ (max b₂ (max b₃ (max b₄ (Real.exp (2 / vc))))), hBB0,
    by positivity, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi E hE r hr
  simp only [max_le_iff] at hb
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hdb1 : 1 ≤ d.b := hb₁.trans hb1
  have hdb : 0 < d.b := by linarith
  obtain ⟨-, -, -, -, -, hnorm⟩ := hNorm n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs E hE
  obtain ⟨-, hZ1, hprob, hae⟩ := hnorm r hr
  have : IsProbabilityMeasure (d.π E r) := hprob
  set β := d.b ^ Q with hβ
  have hβ1 : 1 ≤ β := one_le_pow₀ hdb1
  set K := B₂ * β with hK
  have hK0 : 0 < K := by positivity
  -- one list
  have hone : ∀ m (I : Fin m → X ⊕ Y) w, admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
      |d.normalizedJet E r I w Finset.univ| ≤ B₁ * Real.exp (-c₁ * d.b) ∧
      ∀ s : ℕ, 1 ≤ s → |d.normalizedJet E r I w Finset.univ -
        ∫ γ, shortInsertionTest d E r (logarithmic B₂ Q d.b) s I w γ ∂d.π E r| ≤
          K * Real.exp (-v * s) := by
    intro m I w hI hw
    obtain ⟨_, hL2, hid⟩ := hIns R hR X Y J d hb1 hd hs hi E hE r hr m I w hI hw
    refine ⟨?_, ?_⟩
    · rw [hid]
      exact abs_mean_le hL2 (by positivity)
        (hSmall R hR X Y J d hb2 hd hs hi E hE r hr m I w hI hw)
    · intro s h1s
      obtain ⟨hm, _, hbd, hL, _, _⟩ := hLoc R hR X Y J d hb3 hd hs hi E hE r hr m I w hI hw s h1s
      rw [hid]
      exact abs_mean_sub_le hL2 hm hbd (by positivity) hL
  -- the full list
  have hfull : ∀ m (I : Fin m → X ⊕ Y) w, admissibleJet I → (∀ i, ‖w i‖ ≤ 1) →
      ∀ A D : Finset (Fin m), A.Nonempty → D.Nonempty → Disjoint A D → A ∪ D = Finset.univ →
      ∀ s : ℕ, 1 ≤ s → 10 * s ≤ setDistance (jetSites d I A) (jetSites d I D) →
      |d.normalizedJet E r I w Finset.univ -
        d.normalizedJet E r I w A * d.normalizedJet E r I w D| ≤
        BB * Real.exp (-(c₁ / 4) * d.b - v₀ / 2 * s) := by
    intro m I w hI hw A D hA hD hdisj hUnion s h1s hdist
    have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
    have hIA := admissible_sub hI hA
    have hID := admissible_sub hI hD
    obtain ⟨hz, hzT⟩ := hone m I w hI hw
    obtain ⟨hzA, hzTA⟩ := hone _ _ (w ∘ A.orderEmbOfFin rfl) hIA (fun i => hw _)
    obtain ⟨hzD, hzTD⟩ := hone _ _ (w ∘ D.orderEmbOfFin rfl) hID (fun i => hw _)
    replace hzT := hzT s h1s
    replace hzTA := hzTA s h1s
    replace hzTD := hzTD s h1s
    rw [normalizedJet_univ] at hzA hzTA hzD hzTD
    obtain ⟨hTm, -, hTb, -, -, hTf⟩ :=
      hLoc R hR X Y J d hb3 hd hs hi E hE r hr m I w hI hw s h1s
    obtain ⟨hAm, hAl, hAb, -, -, -⟩ := hLoc R hR X Y J d hb3 hd hs hi E hE r hr _ _
      (w ∘ A.orderEmbOfFin rfl) hIA (fun i => hw _) s h1s
    obtain ⟨hDm, hDl, hDb, -, -, -⟩ := hLoc R hR X Y J d hb3 hd hs hi E hE r hr _ _
      (w ∘ D.orderEmbOfFin rfl) hID (fun i => hw _) s h1s
    rw [jetSites_sub, map_univ_orderEmb] at hAl hDl
    replace hTf := hTf A D hA hD hdisj hUnion hdist
    have hgrow : K * Real.exp (B₂ * s / logarithmic B₂ Q d.b) ≤
        K * Real.exp (vc / 2 * s) :=
      mul_le_mul_of_nonneg_left (growth hB₂ hQ hvc hdb1 hb5 s) hK0.le
    exact pair_bound d E r (hae.mono fun _ h => h.2.1) (hA.image _) (hD.image _)
      (Finset.card_image_le.trans ((by simpa using A.card_le_univ : A.card ≤ m).trans hm9))
      h1s hdist hTm hAm hDm hAl hDl (fun γ => (hTb γ).trans hgrow)
      (fun γ => (hAb γ).trans hgrow) (fun γ => (hDb γ).trans hgrow) hTf hzT hzTA hzTD
      hB₁ hB₂ hBc hK₃ hK₅ hc₁ hP₁ hBB hdb1 rfl hβ hK hvc hcc.le hv₀ (min_le_left _ _)
      (min_le_right _ _) (hpoly d.b hdb1) hz hzA hzD (hsq s h1s)
      (fun A D hA hD F G hF hG hF' hG' =>
        hCov R hR X Y J d hb4 hd hs hi E hE r hr A D hA hD F G hF hG hF' hG')
  -- general subsets
  intro m I w hI hw
  refine ⟨normalizedJet_empty d E r I w hZ1, ?_, ?_⟩
  · intro A hA
    have h := (hone _ _ (w ∘ A.orderEmbOfFin rfl) (admissible_sub hI hA) (fun i => hw _)).1
    rw [normalizedJet_univ] at h
    refine h.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith only [hc₁, hdb]))
      (Real.exp_pos _).le
      hBB0.le)
    rw [hBB]; linarith only [mul_pos hP₁0 hK₅, sq_nonneg B₁]
  · intro A D hA hD hdisj s h1s hdist
    exact of_full d E r (fun _ => BB * Real.exp (-(c₁ / 4) * d.b - v₀ / 2 * s))
      (fun m I w hI hw A D hA hD hdisj hU hdist => hfull m I w hI hw A D hA hD hdisj hU s h1s
        hdist) I w hI hw A D hA hD hdisj hdist

end

end SigmaModel.HistLog
