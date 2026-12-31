module

public import SigmaModel.Proofs.Cost.TraceLow.Comparison
public import SigmaModel.Proofs.Cost.TraceLow.Energy
public import SigmaModel.Proofs.Cost.TraceLow.Combine
public import SigmaModel.Proofs.Model.Literal.SquareGeometry
public import SigmaModel.Statements.Cost.Trace

/-! Combination of the path length, path loss and strip estimates at L5123–L5134. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

open FormCalc

/-- The integrated squared length in the parent box before taking the forward mean. -/
@[expose] noncomputable def rawLength {n J : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (Q : Finset (Site (t 0) (t 0)))
    (W : (Fin n × Fin n) → (rectChain t t).LocHistory J n →
      Idx (Site (t 0) (t 0)) n 1 → ℝ) (ω : (rectChain t t).LocHistory J n) : ℝ :=
  ∑ p ∈ planes n, ∑ I : Idx Q n 1, (W p ω (fun k => ((I k).1, (I k).2))) ^ 2

private theorem rawLength_continuous {n J : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (Q : Finset (Site (t 0) (t 0)))
    (W : (Fin n × Fin n) → (rectChain t t).LocHistory J n →
      Idx (Site (t 0) (t 0)) n 1 → ℝ) (hW : ∀ p, Continuous (W p)) :
    Continuous (rawLength Q W) :=
  continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun _I _ =>
    ((continuous_apply _).comp (hW p)).pow 2

/-- All the normalized error inputs in the interior calculation. -/
structure InteriorData {n J : ℕ} (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β h r m D e C : ℝ)
    (Q S : Finset (Site (t 0) (t 0))) (u : ℝ)
    (W V : (Fin n × Fin n) → (rectChain t t).LocHistory J n →
      Idx (Site (t 0) (t 0)) n 1 → ℝ) : Prop where
  continuousW : ∀ p, Continuous (W p)
  continuousV : ∀ p, Continuous (V p)
  split : ∀ p ∈ planes n, ∀ ω,
    W p ω + V p ω = rotationOn S (planeGen p.1 p.2) (ω 0)
  length : eLpNorm (fun ω => rawLength Q W ω / D - u) (ENNReal.ofReal m)
      ((rectChain t t).locHistoryLaw g b β J) ≤ ENNReal.ofReal (C * e)
  loss : ∀ p ∈ planes n,
    slowNorm β r Q (2 * m) (hatArray (rectChain t t) g b (V p))
      (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal (C * Real.sqrt D * e)
  inside : eLpNorm (tracePart (n := n) β r Q S) (ENNReal.ofReal m)
    (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal (C * D)
  strip : eLpNorm (tracePart (n := n) β h Q (Q \ S)) (ENNReal.ofReal m)
    (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal (C * D * e ^ 2)

/-- The norm of the sum of the squared slow losses, divided by the common length scale. -/
private theorem loss_moment {n J : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (A : ℕ → ℝ) (hn : 3 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (β r m D e C : ℝ) (hm : 1 ≤ m) (hD : 0 < D) (he : 0 < e) (hC : 0 ≤ C)
    (Q : Finset (Site (t 0) (t 0)))
    (V : (Fin n × Fin n) → (rectChain t t).LocHistory J n →
      Idx (Site (t 0) (t 0)) n 1 → ℝ) (hV : ∀ p, Continuous (V p))
    (hloss : ∀ p ∈ planes n, slowNorm β r Q (2 * m)
      (hatArray (rectChain t t) g b (V p)) (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (C * Real.sqrt D * e)) :
    let f := fun η => D⁻¹ * ∑ p ∈ planes n,
      ‖(boxPair β r Q (hatArray (rectChain t t) g b (V p)) η).fst‖ ^ 2
    Measurable f ∧ eLpNorm f (ENNReal.ofReal m) (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal ((planes n).card * C ^ 2 * e ^ 2) := by
  dsimp only
  let X := rectChain t t
  let F p := fun η => ‖(boxPair β r Q (hatArray X g b (V p)) η).fst‖
  have hF (p : Fin n × Fin n) : Measurable (F p) :=
    (boxPair_measurable (by omega : 0 < n) β r Q _
      (hatArray_measurable X g b A (by omega) β hr (V p) (hV p))).2
  have hnorm (p : Fin n × Fin n) (hp : p ∈ planes n) :
      eLpNorm (fun η => F p η ^ 2) (ENNReal.ofReal m) (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal ((C * Real.sqrt D * e) ^ 2) :=
    square_moment (by linarith) (by positivity) (hF p) (hloss p hp)
  refine ⟨(Finset.measurable_sum _ fun p _ => (hF p).pow_const 2).const_mul _, ?_⟩
  have hsum := finite_moment (μ := torusLaw β (t 0) (t 0) n)
    (ENNReal.one_le_ofReal.mpr hm) (planes n) (fun p η => F p η ^ 2)
    (fun _ => (C * Real.sqrt D * e) ^ 2) (fun _ _ => sq_nonneg _) hnorm
  have hsc := scaled_moment (inv_nonneg.mpr hD.le) hsum
  refine hsc.trans (le_of_eq ?_)
  congr 1
  rw [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt hD.le]
  field_simp

/-- Pointwise averaged length and its normalized error. -/
private theorem length_point {n J : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (A : ℕ → ℝ) (hn : 3 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (β D u : ℝ) (hD : 0 < D) (hu : u ≤ 1) (Q : Finset (Site (t 0) (t 0)))
    (W : (Fin n × Fin n) → (rectChain t t).LocHistory J n →
      Idx (Site (t 0) (t 0)) n 1 → ℝ) (hW : ∀ p, Continuous (W p))
    (η : Config (Site (t 0) (t 0)) n) :
    let E := fun ω => |rawLength Q W ω / D - u|
    ∑ p ∈ planes n, ‖boxCls β Q (hatArray (rectChain t t) g b (W p)) η‖ ^ 2 ≤
      D * (1 + doubleMean g b β Q E η) := by
  dsimp only
  let X := rectChain t t
  let f (p : Fin n × Fin n) (ω : X.LocHistory J n) :=
    ∑ I : Idx Q n 1, (W p ω (fun k => ((I k).1, (I k).2))) ^ 2
  let E (ω : X.LocHistory J n) := |rawLength Q W ω / D - u|
  have hf (p : Fin n × Fin n) : Continuous (f p) :=
    continuous_finsetSum _ fun I _ => ((continuous_apply _).comp (hW p)).pow 2
  have hraw : Continuous (rawLength Q W) := rawLength_continuous Q W hW
  have hE : Continuous E := ((hraw.div_const D).sub continuous_const).abs
  calc
    _ ≤ ∑ p ∈ planes n, doubleMean g b β Q (f p) η :=
      Finset.sum_le_sum fun p _ => hat_class_energy g b A (by omega) β hr Q (W p) (hW p) η
    _ = doubleMean g b β Q (rawLength Q W) η :=
      (doubleMean_sum g b β Q A (by omega) hr (planes n) f (fun p _ => hf p) η).symm
    _ ≤ doubleMean g b β Q (fun ω => D + D * E ω) η := by
      apply doubleMean_mono g b β Q A (by omega) hr _ _ hraw (continuous_const.add
        (continuous_const.mul hE))
      intro ω
      have h := le_abs_self (rawLength Q W ω / D - u)
      have he1 : rawLength Q W ω / D ≤ 1 + E ω := by dsimp [E]; linarith
      rw [div_le_iff₀ hD] at he1
      change rawLength Q W ω ≤ D + D * E ω
      exact he1.trans_eq (by ring)
    _ = _ := by rw [doubleMean_affine g b β Q A (by omega) hr D D E hE η]; ring

/-- Finish the before-interpolation bound from the two path estimates and the
subdivision bounds at the two radii. -/
theorem interior_bound (boxCost : BoxCost.Stmt) {n J ℓ : ℕ} {t : ℕ → ℕ}
    [∀ i, NeZero (t i)] (g : ℕ → StepGrid) (b A : ℕ → ℝ) (hn : 3 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (hc : (rectChain t t).IsCompatible g J)
    {β B B' h r e C m : ℝ} (hβ : 0 < β) (hB : 0 < B) (hB' : 0 < B')
    (hh : 0 < h) (hr' : 0 < r) (he : 0 < e) (he1 : e ≤ 1)
    (hC : 0 ≤ C) (hm : 1 ≤ m) (hrh : r / h ≤ e) (ht : B' / B ≤ 1 + C * e)
    (hℓ : 0 < ℓ) (hR : ℓ ≤ t 0)
    (S : Finset (Site (t 0) (t 0))) (hS : S ⊆ square 0 ℓ)
    (W V : (Fin n × Fin n) → (rectChain t t).LocHistory J n →
      Idx (Site (t 0) (t 0)) n 1 → ℝ)
    (data : InteriorData t g b β h r m ((ℓ : ℝ) ^ 2 * ((n : ℝ) - 1) * (B' / β))
      e C (square 0 ℓ) S ((S.card : ℝ) / (ℓ : ℝ) ^ 2) W V) :
    let K := C + (planes n).card * C ^ 2
    TraceBound (n := n) β B (0 : Site (t 0) (t 0)) ℓ h m
      ((K + (1 + K) * (3 + 12 * K)) * e) := by
  dsimp only
  let X := rectChain t t
  let Q := square (0 : Site (t 0) (t 0)) ℓ
  let μ := torusLaw β (t 0) (t 0) n
  let D := (ℓ : ℝ) ^ 2 * ((n : ℝ) - 1) * (B' / β)
  let u := (S.card : ℝ) / (ℓ : ℝ) ^ 2
  let K := C + (planes n).card * C ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCK : C ≤ K := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hDK : (planes n).card * C ^ 2 ≤ K := by dsimp [K]; linarith
  have hd : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hu : u ≤ 1 := by
    have hcard := Finset.card_le_card hS
    rw [(SquareGeometry.proof _ _ (0 : Site (t 0) (t 0)) hR).1] at hcard
    apply (div_le_one (by positivity : 0 < (ℓ : ℝ) ^ 2)).2
    exact_mod_cast hcard
  let F (η : Config (Site (t 0) (t 0)) n) :=
    doubleMean g b β Q (fun ω => |rawLength Q W ω / D - u|) η
  let U (η : Config (Site (t 0) (t 0)) n) := D⁻¹ * ∑ p ∈ planes n,
    ‖(boxPair β r Q (hatArray X g b (V p)) η).fst‖ ^ 2
  let T (η : Config (Site (t 0) (t 0)) n) := D⁻¹ * tracePart β r Q S η
  let E (η : Config (Site (t 0) (t 0)) n) := D⁻¹ * tracePart β h Q (Q \ S) η
  let Z (η : Config (Site (t 0) (t 0)) n) := traceRatio β h 0 ℓ η / (B / β)
  have hlen : Continuous (fun ω => rawLength Q W ω / D - u) :=
    ((rawLength_continuous Q W data.continuousW).div_const D).sub continuous_const
  have hlen' := doubleMean_moment g b β Q A hn hr hc m hm _ hlen.abs
  have hF : eLpNorm F (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (K * e) := by
    refine hlen'.2.trans ?_
    have heq := eLpNorm_norm (p := ENNReal.ofReal m)
      (μ := X.locHistoryLaw g b β J) _ hlen.aestronglyMeasurable
    simp only [Real.norm_eq_abs] at heq
    rw [heq]
    exact data.length.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCK he.le))
  have hU := loss_moment g b A hn hr β r m D e C hm hD he hC Q V
    data.continuousV data.loss
  have hUM : eLpNorm U (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (K * e ^ 2) :=
    hU.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDK (sq_nonneg e)))
  have hT : eLpNorm T (ENNReal.ofReal m) μ ≤ ENNReal.ofReal K := by
    refine (scaled_moment (inv_nonneg.mpr hD.le) data.inside).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rwa [show D⁻¹ * (C * D) = C by field_simp]
  have hE : eLpNorm E (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (K * e ^ 2) := by
    refine (scaled_moment (inv_nonneg.mpr hD.le) data.strip).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [show D⁻¹ * (C * D * e ^ 2) = C * e ^ 2 by field_simp]
    exact mul_le_mul_of_nonneg_right hCK (sq_nonneg _)
  have hsplit (p : Fin n × Fin n) (hp : p ∈ planes n) :
      rotationOn S (planeGen p.1 p.2) = hatArray X g b (W p) + hatArray X g b (V p) := by
    rw [← hatArray_add X g b A (by omega) hr _ _ (data.continuousW p) (data.continuousV p)]
    simp_rw [data.split p hp]
    exact (hatArray_bottom X g b A (by omega) hr _).symm
  have hpoint (η : Config (Site (t 0) (t 0)) n) :
      Z η ≤ (B' / B) * ((1 + e) ^ 2 * (1 + F η) +
        (1 + e) * (1 + e⁻¹) * U η + (1 + e) * e ^ 2 * T η + (1 + e⁻¹) * E η) := by
    have h1 := trace_comparison (by omega : 0 < n) hβ hh hr' he Q S hS
      (fun p => hatArray X g b (W p)) (fun p => hatArray X g b (V p)) hsplit η
      (fun p _ => box_memLp (by omega) β Q _ (hatArray_component X g b A (by omega) β hr
        (W p) (data.continuousW p)) η)
      (fun p _ => box_memLp (by omega) β Q _ (hatArray_component X g b A (by omega) β hr
        (V p) (data.continuousV p)) η)
    have hlength := length_point g b A hn hr β D u hD hu Q W data.continuousW η
    have h2 : tracePart β h Q Q η ≤
        (1 + e) ^ 2 * (D * (1 + F η)) +
        (1 + e) * (1 + e⁻¹) *
          (∑ p ∈ planes n, ‖(boxPair β r Q (hatArray X g b (V p)) η).fst‖ ^ 2) +
        (1 + e) * e ^ 2 * tracePart β r Q S η +
        (1 + e⁻¹) * tracePart β h Q (Q \ S) η := by
      refine h1.trans ?_
      gcongr
      exact tracePart_nonneg β r Q S η
    have heq : Z η = (B' / B) * (D⁻¹ * tracePart β h Q Q η) := by
      dsimp only [Z, D, Q]
      rw [tracePart_full boxCost hn hℓ hR hβ hh]
      field_simp
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hB'.le hB.le)
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hD.le)).trans (le_of_eq ?_)
    dsimp only [U, T, E]
    field_simp
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β _ _
  have htK : B' / B ≤ 1 + K * e :=
    ht.trans (by gcongr)
  obtain ⟨G, hG, hMG, hGZ⟩ := combine_errors μ hm he he1 hK
    (div_nonneg hB'.le hB.le) htK F U T E Z hlen'.1 hU.1
    ((tracePart_measurable (by omega) β r Q S).const_mul _)
    ((tracePart_measurable (by omega) β h Q (Q \ S)).const_mul _)
    (fun η => doubleMean_nonneg g b β Q _ (fun _ => abs_nonneg _) η)
    (fun η => mul_nonneg (inv_nonneg.mpr hD.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun η => mul_nonneg (inv_nonneg.mpr hD.le) (tracePart_nonneg β r Q S η))
    (fun η => mul_nonneg (inv_nonneg.mpr hD.le) (tracePart_nonneg β h Q (Q \ S) η))
    hF hUM hT hE hpoint
  refine ⟨G, hG, hMG, Filter.Eventually.of_forall fun η => ⟨(hGZ η).1, ?_⟩⟩
  rw [← div_div]
  exact (hGZ η).2

end SigmaModel.CostTraceLow

