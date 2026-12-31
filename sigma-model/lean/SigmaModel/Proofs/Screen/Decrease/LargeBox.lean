module
public import SigmaModel.Proofs.Screen.Decrease.Pointwise
public import SigmaModel.Proofs.Screen.Interior.InverseMeasurable

/-! Exterior averaging of the interior commutator estimate (L6074–L6078). -/

public section
open MeasureTheory
open scoped ENNReal ENat NNReal InnerProductSpace
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenInterior

private theorem inverse_integrable {n t w p : ℕ} (hn : 2 ≤ n) (β r : ℝ)
    (hβ : 0 < β) (hr : 0 < r) (X : Finset (Site t w))
    (W : Config (Site t w) n → Idx (Site t w) n (p+1) → ℂ)
    (hW : ∀ I, Continuous fun q => W q I)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    Integrable (screenBoxInverse β r X W) μ := by
  obtain ⟨hm,⟨K,hK⟩,_⟩ := ScreenInverseMeasurable.proof n t w p hn β r hβ hr X W hW
  apply Integrable.of_bound hm.aestronglyMeasurable K
  filter_upwards [] with η
  rw [Real.norm_of_nonneg (show 0 ≤ screenBoxInverse β r X W η from sq_nonneg _)]
  exact hK η

/-- With the two averaged commutator bounds, the cutoff test yields logarithmic decay. -/
theorem large_box_average {n t w : ℕ} (hComplex : FormComplexify.Stmt)
    (hn : 3 ≤ n) (β r h v a : ℝ) (hβ : 0 < β) (hr : 1 ≤ r)
    (hh : 0 < h) (hv : 0 < v) (ha : 0 < a) (hs : r/h ≤ 1/a) (hl : v/h ≤ 1/a)
    (X : Finset (Site t w)) (hX : ∃ x, x ∉ X)
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n)
    (hA : A ∈ planes n) (hdiag : ∀ x, f x x = 1) (hsymm : ∀ x y, f x y = f y x)
    (P : Set (Site t w)) (hP : ∀ x : X, x.val ∉ P → boundaryLayer X h x = 0)
    (C M G K : ℝ) (hC : 0 < C) (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] :
    let ν := fun η => condLaw β X η
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => planeGen A.1 A.2)
    let Y := fun η => (boxPair β h X U η).fst
    let W := fun q I => (commOneSource β X f A P q I : ℂ)
    let O := fun q I => (commOneSource β X f A Pᶜ q I : ℂ)
    let m := fun η => ‖boxPair β h X U η‖^2
    let u := fun η => ‖boxPair β r X U η‖^2
    let t := fun η => β/v^2 * screenBoxInverse β r X (commTwoSource X f A) η
    let w := screenBoxInverse β r X W
    let Q := fun η => (4*r^2)^⌊h⌋₊/(Nat.factorial (2*⌊h⌋₊) : ℝ) *
      ‖boxCls β X O η‖
    ∀ (V : ∀ η, FormSp ℝ (ν η) 1) (D : ∀ η, PairSp ℝ (ν η) 0),
      (∀ η, IsLabelMul (fun l : Fin 1 → X => screenInteriorCutoff X h (l 0)) (Y η) (V η)) →
      (∀ η, WithLp.toLp 2 (V η,D η) ∈ hodgeGraph ℝ (ν η) (fun _ => h/√β) 0) →
      (∀ η, ‖V η‖ ≤ ‖Y η‖) → (∀ η, Q η^2 ≤ G*M/a) →
      let e := fun η => ‖V η‖^2+‖D η‖^2
      let b := fun η => ⟪boxCls β X U η,Y η-V η⟫_ℝ
      Integrable e μ → Integrable b μ →
      (∫ η, e η ∂μ) ≤ K*M →
      |∫ η, b η ∂μ| ≤ K*√((∫ η, m η ∂μ)*(M/a)) →
      (∫ η, u η ∂μ) ≤ K*M →
      (∫ η, t η ∂μ) ≤ K*M →
      (∫ η, w η ∂μ) ≤ K*M/a →
      (∫ η, m η ∂μ) ≤
        2*(K^2+(1+√C+2*C+2*G)*(4*K+1))*(M/a) := by
  intro ν U Y W O m u t w Q V D hV hD hnorm hQ e b he hb heb hbb hub htb hwb
  have hn' : 0 < n := by omega
  have hn₂ : 2 ≤ n := by omega
  have hm : Integrable m μ := box_pair_integrable hn' β h X _ μ
  have hu : Integrable u μ := box_pair_integrable hn' β r X _ μ
  have ht : Integrable t μ :=
    (inverse_integrable hn₂ β r hβ (by linarith) X (commTwoSource X f A)
      (commTwoSource_continuous _ _ _) μ).const_mul _
  have hw : Integrable w μ := inverse_integrable hn₂ β r hβ (by linarith) X W
    (fun I => Complex.continuous_ofReal.comp (commOneSource_continuous _ _ _ _ _ I)) μ
  exact average_decay μ m b e u t w hm hb he hu ht hw M a (1+√C+2*C+2*G) K hM ha
    (by positivity) (fun _ => sq_nonneg _) hbb heb hub htb hwb (fun η =>
      pointwise_pair_decay hComplex hn β r h v a hβ hr hh hv ha hs hl
        X hX f A hA hdiag hsymm P hP C M G hC hM hG hfilter η
        (V η) (D η) (hV η) (hD η) (hnorm η) (hQ η))


/-- Use the interior estimate to choose a family of cutoff tests and apply the averaged bound. -/
theorem large_box_of_interior {n t w : ℕ} (hComplex : FormComplexify.Stmt)
    (hn : 3 ≤ n) (β r h v a S : ℝ) (hβ : 0 < β) (hr : 1 ≤ r)
    (hh : 1 ≤ h) (hv : 0 < v) (ha : 0 < a)
    (hs : r/h ≤ 1/a) (hl : v/h ≤ 1/a) (hhs : h/S ≤ 1/a)
    (X : Finset (Site t w)) (hX : ∃ x, x ∉ X)
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n)
    (hA : A ∈ planes n) (hdiag : ∀ x, f x x = 1) (hsymm : ∀ x y, f x y = f y x)
    (P : Set (Site t w)) (hP : ∀ x : X, x.val ∉ P → boundaryLayer X h x = 0)
    (C M G K : ℝ) (hC : 0 < C) (hM : 0 ≤ M) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] :
    let ν := fun η => condLaw β X η
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => planeGen A.1 A.2)
    let Y := fun η => (boxPair β h X U η).fst
    let W := fun q I => (commOneSource β X f A P q I : ℂ)
    let O := fun q I => (commOneSource β X f A Pᶜ q I : ℂ)
    let m := ∫ η, ‖boxPair β h X U η‖^2 ∂μ
    (∀ (V : ∀ η, FormSp ℝ (ν η) 1) (D : ∀ η, PairSp ℝ (ν η) 0),
      (∀ η, IsLabelMul (fun l : Fin 1 → X => screenInteriorCutoff X h (l 0)) (Y η) (V η)) →
      (∀ η, WithLp.toLp 2 (V η,D η) ∈ hodgeGraph ℝ (ν η) (fun _ => h/√β) 0) →
      Integrable (fun η => ‖V η‖^2+‖D η‖^2) μ ∧
        (∫ η, ‖V η‖^2+‖D η‖^2 ∂μ) ≤ K*M ∧
      Integrable (fun η => ⟪boxCls β X U η,Y η-V η⟫_ℝ) μ ∧
        |∫ η, ⟪boxCls β X U η,Y η-V η⟫_ℝ ∂μ| ≤ K*√(m*M*h/S)) →
    (∀ η, ((4*r^2)^⌊h⌋₊/(Nat.factorial (2*⌊h⌋₊) : ℝ) * ‖boxCls β X O η‖)^2 ≤ G*M/a) →
    (∫ η, ‖boxPair β r X U η‖^2 ∂μ) ≤ K*M →
    (∫ η, screenBoxInverse β r X (commTwoSource X f A) η ∂μ) ≤ K*M*v^2/β →
    (∫ η, screenBoxInverse β r X W η ∂μ) ≤ K*M/a →
    m ≤ 2*(K^2+(1+√C+2*C+2*G)*(4*K+1))*(M/a) := by
  intro ν U Y W O m hInt hQ hu ht hw
  classical
  have hChoose (η : Config (Site t w) n) := cutoff_exists hn β h hβ hh X
    (planeGen A.1 A.2) (plane_skew A) η
  choose V D hV hD hnV using hChoose
  obtain ⟨he,he₀,hb,hb₀⟩ := hInt V D hV hD
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  have hbb : |∫ η, ⟪boxCls β X U η,Y η-V η⟫_ℝ ∂μ| ≤ K*√(m*(M/a)) := by
    refine hb₀.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK)
    calc
      _ = m*M*(h/S) := by ring
      _ ≤ m*M*(1/a) := mul_le_mul_of_nonneg_left hhs (mul_nonneg hm hM)
      _ = _ := by ring
  have ht' : (∫ η, β/v^2 * screenBoxInverse β r X (commTwoSource X f A) η ∂μ) ≤ K*M := by
    rw [integral_const_mul]
    calc
      _ ≤ β/v^2*(K*M*v^2/β) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by field_simp
  exact large_box_average hComplex hn β r h v a hβ hr (by linarith) hv ha hs hl
    X hX f A hA hdiag hsymm P hP C M G K hC hM hG hfilter μ V D hV hD hnV hQ
    he hb he₀ hbb hu ht' hw

end SigmaModel.ScreenDecrease
