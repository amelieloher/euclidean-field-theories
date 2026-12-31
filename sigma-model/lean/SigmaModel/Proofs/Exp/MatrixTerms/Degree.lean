module

public import SigmaModel.Proofs.Exp.MatrixTerms.WalkJets
public import SigmaModel.Proofs.Exp.MatrixTerms.BudgetWords
public import SigmaModel.Proofs.Exp.MatrixTerms.SpinLinks
import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-!
# Bounds at a fixed ordinary insertion count (L1604–L1614)

The trace uses one quadratic chord for every insertion. The tangent term has
two endpoint links, each paying a relative chord and a displacement. The
support coefficient is bounded by the common finite walk count.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

@[expose] noncomputable def spinLinkConstant (n : ℕ) : ℝ :=
  Classical.choose (spin_link_constants n)

theorem spinLinkConstant_ge (n : ℕ) : 1 ≤ spinLinkConstant n :=
  (Classical.choose_spec (spin_link_constants n)).1

/-- The geometric and field estimates used at a fixed state and support. -/
structure LinkDomain (P : Finset G') (K B Z : ℝ) : Prop where
  strength : 1 ≤ K
  small : 0 ≤ X.u' ∧ X.u' ≤ 1 ∧ X.u' ≤ B ∧ X.u' ≤ Z
  precision : ∀ x y : X.freeIn s P, |X.prec x y| ≤ K
  covariance : ∀ x y : X.freeIn s P, |X.covK s.B s.m x y| ≤ K
  precision_range : ∀ x y, X.range < X.T.dist x y → X.prec x y = 0
  covariance_range : ∀ x y, X.range < X.T.dist x y → X.covK s.B s.m x y = 0
  symmetric : ∀ x y, X.T.dist x y = X.T.dist y x
  chord : ∀ x y : X.freeIn s P, X.T.dist x y ≤ X.range →
    ‖(X.parent s.V x : Amb n) - X.parent s.V y‖ ≤ B
  coordinate : ∀ x : X.freeIn s P, ‖(s.q x : Amb n) - X.parent s.V x‖ ≤ Z
  mean : ∀ x : X.freeIn s P,
    JetAt 8 X.u' (fun W => X.mu {s with V := W} x) s.V Z

@[expose] noncomputable def radialBudget (n : ℕ) (K B : ℝ) : ℝ :=
  K * spinLinkConstant n * B ^ 2

@[expose] noncomputable def endpointBudget (n : ℕ) (K B Z : ℝ) : ℝ :=
  jetProductConstant * K * spinLinkConstant n ^ 2 * B * Z

theorem covariance_jet {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (x y : X.freeIn s P) :
    JetAt 8 X.u' (fun W => covarianceLinks X {s with V := W} x y) s.V K := by
  apply SquareNormal.jet_mono
    (SquareNormal.jet_const (r := 8) (u := X.u') (V := s.V) (X.covK s.B s.m x y))
  simpa [Real.norm_eq_abs] using h.covariance x y

theorem radial_jet {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (x y : X.freeIn s P) (hxy : X.T.dist x y ≤ X.range) :
    JetAt 8 X.u' (fun W => chordLinks X {s with V := W} x y) s.V (radialBudget n K B) := by
  have hspin := (Classical.choose_spec (spin_link_constants n)).2 G' s.V
    (X.T.blockOf X.g X.T' x) (X.T.blockOf X.g X.T' y) (s.q x) X.u' B Z
    h.small.1 h.small.2.1 h.small.2.2.1 h.small.2.2.2 (h.chord x y hxy) (h.coordinate x)
  have hj : JetAt 8 X.u' (fun W =>
      ‖(X.parent W x : Amb n) - X.parent W y‖ ^ 2) s.V (spinLinkConstant n * B ^ 2) :=
    hspin.1
  have hs := SquareNormal.jet_smul hj (-(X.prec x y) / 2)
  apply SquareNormal.jet_mono
    (B := |-(X.prec x y) / 2| * (spinLinkConstant n * B ^ 2))
  · simpa [chordLinks, precisionLinks, chordMat, smul_eq_mul] using hs
  · have hD : 0 ≤ spinLinkConstant n := (spinLinkConstant_ge n).trans' zero_le_one
    have hA : |-(X.prec x y) / 2| ≤ K := by
      rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith [h.precision x y, abs_nonneg (X.prec x y)]
    unfold radialBudget
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hA (mul_nonneg hD (sq_nonneg B))

theorem coordinate_jet {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (x : X.freeIn s P) :
    JetAt 8 X.u' (fun W => X.coord W s.q x) s.V (spinLinkConstant n * Z) := by
  have hspin := (Classical.choose_spec (spin_link_constants n)).2 G' s.V
    (X.T.blockOf X.g X.T' x) (X.T.blockOf X.g X.T' x) (s.q x) X.u' B Z
    h.small.1 h.small.2.1 h.small.2.2.1 h.small.2.2.2
    (by simpa using h.small.1.trans h.small.2.2.1) (h.coordinate x)
  exact hspin.2.2

theorem endpoint_jet {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (z : Config G' n → G → Amb n)
    (hz : ∀ x : X.freeIn s P, JetAt 8 X.u' (fun W => z W x) s.V (spinLinkConstant n * Z))
    (x y : X.freeIn s P) (hxy : X.T.dist x y ≤ X.range) :
    JetAt 8 X.u' (fun W => endpointLink (precisionLinks X) (X.parent W) (z W) x y)
      s.V (endpointBudget n K B Z) := by
  have hspin := (Classical.choose_spec (spin_link_constants n)).2 G' s.V
    (X.T.blockOf X.g X.T' x) (X.T.blockOf X.g X.T' y) (s.q x) X.u' B Z
    h.small.1 h.small.2.1 h.small.2.2.1 h.small.2.2.2 (h.chord x y hxy) (h.coordinate x)
  have hD : 0 ≤ spinLinkConstant n := (spinLinkConstant_ge n).trans' zero_le_one
  have hB : 0 ≤ B := h.small.1.trans h.small.2.2.1
  have hZ : 0 ≤ Z := h.small.1.trans h.small.2.2.2
  have hK : 0 ≤ K := h.strength.trans' zero_le_one
  have ht := SquareNormal.jet_smul hspin.2.1 (X.prec x y)
  have ht' := SquareNormal.jet_mono ht
    (mul_le_mul_of_nonneg_right (h.precision x y) (mul_nonneg hD hB))
  have hi := jet_inner (by positivity : 0 ≤ K * (spinLinkConstant n * B))
    (by positivity : 0 ≤ spinLinkConstant n * Z) ht' (hz x)
  have he : jetProductConstant * (K * (spinLinkConstant n * B)) *
      (spinLinkConstant n * Z) = endpointBudget n K B Z := by
    unfold endpointBudget
    ring
  rw [he] at hi
  exact hi

@[expose] noncomputable def traceEnvelope (K B : ℝ) (j : ℕ) (o : G') (P : Finset G') : ℝ :=
  jetProductConstant ^ (2 * (j + 1)) * (K * radialBudget n K B) ^ (j + 1) *
    walkCount X (2 * (j + 1)) o P

@[expose] noncomputable def tangentEnvelope (K B Z : ℝ) (j : ℕ) (o : G')
    (P : Finset G') : ℝ :=
  |X.b / 2| * jetProductConstant ^ (2 * j + 3) *
    ((K * radialBudget n K B) ^ j * (K * endpointBudget n K B Z ^ 2)) *
    walkCount X (2 * j + 3) o P

theorem trace_degree_jet {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G') (j : ℕ) :
    JetAt 8 X.u'
      (fun W => X.walkSum {s with V := W}
        (wordAt X {s with V := W} (2 * (j + 1)) (traceLinks X {s with V := W} j)
          (traceEndpoints j)) o P)
      s.V (traceEnvelope X K B j o P) := by
  have hK : 0 ≤ K := h.strength.trans' zero_le_one
  have hD : 0 ≤ spinLinkConstant n := (spinLinkConstant_ge n).trans' zero_le_one
  have hN : 0 ≤ radialBudget n K B := by unfold radialBudget; positivity
  have ha (x y : G) : |traceEndpoints j x y| ≤ 1 := by
    unfold traceEndpoints
    split
    · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
      apply (div_le_one (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) j]
    · norm_num
  have hz (W : Config G' n) (i : Fin (2 * (j + 1))) (x y : G)
      (hxy : X.range < X.T.dist x y) : traceLinks X {s with V := W} j i x y = 0 := by
    unfold traceLinks
    apply pairedLinks_zero
    · exact h.covariance_range x y hxy
    · simp [chordLinks, chordMat, precisionLinks, h.precision_range x y hxy]
  have hjet (v : Fin (2 * (j + 1) + 1) → X.freeIn s P)
      (hv : WalkEligible X o P (fun i => v i)) (i : Fin (2 * (j + 1))) :
      JetAt 8 X.u' (fun W => traceLinks X {s with V := W} j i
        (v i.castSucc) (v i.succ)) s.V (pairedBudget K (radialBudget n K B) (j + 1) i) := by
    unfold traceLinks
    exact pairedLinks_jet _ _ _ _ (covariance_jet X s h _ _)
      (radial_jet X s h _ _ (hv.2.2 i)) _ _
  have H := localized_word_jet X s hg hc (2 * (j + 1))
    (fun W => traceLinks X {s with V := W} j) (traceEndpoints j) o P 1
    (pairedBudget K (radialBudget n K B) (j + 1)) zero_le_one ha
    (pairedBudget_nonneg hK hN _) hz hjet
  simpa only [traceEnvelope, one_mul, pairedBudget_prod] using H

theorem tangent_degree_jet {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G') (j : ℕ)
    (z : Config G' n → G → Amb n)
    (hz : ∀ x : X.freeIn s P, JetAt 8 X.u' (fun W => z W x) s.V (spinLinkConstant n * Z)) :
    JetAt 8 X.u'
      (fun W => X.walkSum {s with V := W}
        (wordAt X {s with V := W} (2 * j + 3) (tangentLinks X {s with V := W} (z W) j)
          (fun _ _ => -(X.b / 2))) o P)
      s.V (tangentEnvelope X K B Z j o P) := by
  have hK : 0 ≤ K := h.strength.trans' zero_le_one
  have hD : 0 ≤ spinLinkConstant n := (spinLinkConstant_ge n).trans' zero_le_one
  have hB : 0 ≤ B := h.small.1.trans h.small.2.2.1
  have hZ : 0 ≤ Z := h.small.1.trans h.small.2.2.2
  have hJ := jetProductConstant_pos.le
  have hN : 0 ≤ radialBudget n K B := by unfold radialBudget; positivity
  have hEP : 0 ≤ endpointBudget n K B Z := by unfold endpointBudget; positivity
  let budget : Fin (2 * j + 3) → ℝ := Fin.cons (endpointBudget n K B Z)
    (finalBudget K (radialBudget n K B) (endpointBudget n K B Z) j)
  have hbudget (i : Fin (2 * j + 3)) : 0 ≤ budget i := by
    refine Fin.cases ?_ ?_ i
    · exact hEP
    · exact finalBudget_nonneg hK hN hEP _
  have hzero (W : Config G' n) (i : Fin (2 * j + 3)) (x y : G)
      (hxy : X.range < X.T.dist x y) :
      tangentLinks X {s with V := W} (z W) j i x y = 0 := by
    let E := endpointLink (precisionLinks X) (X.parent W) (z W)
    have he : E x y = 0 := by
      simp [E, endpointLink, precisionLinks, h.precision_range x y hxy]
    have he' : Eᵀ x y = 0 := by
      have hrev : X.range < X.T.dist y x := (h.symmetric x y) ▸ hxy
      simp [E, endpointLink, precisionLinks, Matrix.transpose_apply, h.precision_range y x hrev]
    unfold tangentLinks
    refine Fin.cases ?_ ?_ i
    · exact he
    · intro l
      apply finalLinks_zero
      · exact h.covariance_range x y hxy
      · simp [chordLinks, chordMat, precisionLinks, h.precision_range x y hxy]
      · exact he'
  have hjet (v : Fin (2 * j + 4) → X.freeIn s P)
      (hv : WalkEligible X o P (fun i => v i)) (i : Fin (2 * j + 3)) :
      JetAt 8 X.u' (fun W => tangentLinks X {s with V := W} (z W) j i
        (v i.castSucc) (v i.succ)) s.V (budget i) := by
    let x := v i.castSucc
    let y := v i.succ
    have hxy := hv.2.2 i
    have hyx : X.T.dist y x ≤ X.range := (h.symmetric x y) ▸ hxy
    have he := endpoint_jet X s h z hz x y hxy
    have he' := endpoint_jet X s h z hz y x hyx
    have hn := SquareNormal.jet_smul (radial_jet X s h x y hxy) (-1)
    have hn' : JetAt 8 X.u' (fun W => (-chordLinks X {s with V := W}) x y)
        s.V (radialBudget n K B) := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul, Matrix.neg_apply] using hn
    -- The indices of the path are fixed while the link type is inspected.
    change JetAt 8 X.u' (fun W => tangentLinks X {s with V := W} (z W) j i x y)
      s.V (budget i)
    generalize hi : i = l
    unfold tangentLinks budget
    refine Fin.cases ?_ ?_ l
    · exact he
    · intro l'
      exact finalLinks_jet _ _ _ _ _ (covariance_jet X s h x y) hn' he' j l'
  have H := localized_word_jet X s hg hc (2 * j + 3)
    (fun W => tangentLinks X {s with V := W} (z W) j) (fun _ _ => -(X.b / 2))
    o P |X.b / 2| budget (abs_nonneg _) (fun _ _ => by simp) hbudget hzero hjet
  simpa only [tangentEnvelope, budget, tangentBudget_prod] using H

@[expose] noncomputable def matDegree (j : ℕ) (o : G') (P : Finset G') : ℝ :=
  X.walkSum s (fun R x => X.matAt s R j x) o P

@[expose] noncomputable def degreeEnvelope (K B Z : ℝ) (j : ℕ) (o : G') (P : Finset G') : ℝ :=
  traceEnvelope X K B j o P + 2 * tangentEnvelope X K B Z j o P

private theorem walkSum_add (f g : (R : Finset G') → X.freeIn s R → ℝ) (o : G')
    (P : Finset G') :
    X.walkSum s (fun R x => f R x + g R x) o P =
      X.walkSum s f o P + X.walkSum s g o P := by
  have he (R : Finset G') (x : X.freeIn s R) :
      (if X.T.blockOf X.g X.T' x = o then f R x + g R x else 0) =
        (if X.T.blockOf X.g X.T' x = o then f R x else 0) +
        (if X.T.blockOf X.g X.T' x = o then g R x else 0) := by split <;> simp_all
  unfold StepOn.walkSum
  simp_rw [he, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_add_distrib]

private theorem walkSum_sub (f g : (R : Finset G') → X.freeIn s R → ℝ) (o : G')
    (P : Finset G') :
    X.walkSum s (fun R x => f R x - g R x) o P =
      X.walkSum s f o P - X.walkSum s g o P := by
  have he (R : Finset G') (x : X.freeIn s R) :
      (if X.T.blockOf X.g X.T' x = o then f R x - g R x else 0) =
        (if X.T.blockOf X.g X.T' x = o then f R x else 0) -
        (if X.T.blockOf X.g X.T' x = o then g R x else 0) := by split <;> simp_all
  unfold StepOn.walkSum
  simp_rw [he, Finset.sum_sub_distrib, mul_sub]
  rw [Finset.sum_sub_distrib]

/-- Each ordinary degree has the required small factors before taking the tail. -/
theorem matDegree_jet {P : Finset G'} {K B Z : ℝ} (h : LinkDomain X s P K B Z)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G') (j : ℕ) :
    JetAt 8 X.u' (fun W => matDegree X {s with V := W} j o P) s.V
      (degreeEnvelope X K B Z j o P) := by
  have hZ : 0 ≤ Z := h.small.1.trans h.small.2.2.2
  have ht := trace_degree_jet X s h hg hc o j
  have h₁ := tangent_degree_jet X s h hg hc o j (fun W => X.coord W s.q)
    (coordinate_jet X s h)
  have hm (x : X.freeIn s P) :
      JetAt 8 X.u' (fun W => X.mu {s with V := W} x) s.V (spinLinkConstant n * Z) :=
    SquareNormal.jet_mono (h.mean x) (le_mul_of_one_le_left hZ (spinLinkConstant_ge n))
  have h₂ := tangent_degree_jet X s h hg hc o j (fun W => X.mu {s with V := W}) hm
  have he : (fun W => matDegree X {s with V := W} j o P) =
      fun W => X.walkSum {s with V := W}
        (wordAt X {s with V := W} (2 * (j + 1)) (traceLinks X {s with V := W} j)
          (traceEndpoints j)) o P +
      (X.walkSum {s with V := W}
        (wordAt X {s with V := W} (2 * j + 3)
          (tangentLinks X {s with V := W} (X.coord W s.q) j) (fun _ _ => -(X.b / 2))) o P -
      X.walkSum {s with V := W}
        (wordAt X {s with V := W} (2 * j + 3)
          (tangentLinks X {s with V := W} (X.mu {s with V := W}) j)
          (fun _ _ => -(X.b / 2))) o P) := by
    funext W
    unfold matDegree
    simp_rw [matAt_words, walkSum_add, walkSum_sub]
  rw [he, show degreeEnvelope X K B Z j o P =
    traceEnvelope X K B j o P +
      (tangentEnvelope X K B Z j o P + tangentEnvelope X K B Z j o P) by
      unfold degreeEnvelope; ring]
  exact SquareNormal.jet_add ht (SquareNormal.jet_sub h₁ h₂)

end SigmaModel.ExpMatrixTerms
