module

public import SigmaModel.Proofs.FieldLimit.Coupling.TimeDrift
public import SigmaModel.Proofs.FieldLimit.Coupling.PairDifference
public import SigmaModel.Proofs.FieldLimit.Coupling.Endpoint
import all SigmaModel.Proofs.FieldLimit.Coupling.PairDifference
import all SigmaModel.Proofs.FieldLimit.Coupling.WindowTests
import all SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare
import all SigmaModel.Proofs.FieldLimit.Coupling.HeatTime

/-! # Endpoint and drift errors after subtracting the paired stopped tests,
L8192–L8203. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingProof

variable {n R J : ℕ} [NeZero R] {Ω : Type} [MeasurableSpace Ω]

private theorem add_lp_bound {P : Measure Ω} (F G : Ω → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : eLpNorm F 2 P ≤ ENNReal.ofReal A) (hg : eLpNorm G 2 P ≤ ENNReal.ofReal B) :
    eLpNorm (F + G) 2 P ≤ ENNReal.ofReal (A + B) := by
  rw [ENNReal.ofReal_add hA hB]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hf hg)

private theorem sub_lp_bound {P : Measure Ω} (F G : Ω → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : eLpNorm F 2 P ≤ ENNReal.ofReal A) (hg : eLpNorm G 2 P ≤ ENNReal.ofReal B) :
    eLpNorm (F - G) 2 P ≤ ENNReal.ofReal (A + B) := by
  rw [sub_eq_add_neg]
  exact add_lp_bound F (-G) A B hA hB hf (by rwa [eLpNorm_neg])

omit [MeasurableSpace Ω] in
/-- The terminal coordinate of the mesh martingale is the endpoint difference
minus the drift integrated to that coordinate's release time. -/
theorem fieldMeshTerminal_coord (q : ℝ≥0 → Ω → Config (Site R R) n)
    {d : ℕ} {θ T : ℝ} (τ : Fin d → ℝ) (hτ : ∀ i, τ i ∈ Icc 0 T)
    (V : (Site R R → Amb n) → ℝ) (G : ℝ × (Site R R → Amb n) → Amb d)
    (i : Fin d) (o : Ω) :
    fieldMeshTerminal θ T τ V G q o i =
      G (τ i, ambient (q ((θ * τ i).toNNReal) o)) i -
      G (0, ambient (q 0 o)) i -
      ∫ t in Icc 0 (τ i),
        let w := ambient (q ((θ * t).toNNReal) o)
        fderiv ℝ (fun s => G (s, w) i) t 1 +
          θ * Bg.spinDiffusionGen V (fun w' => G (t, w') i) w := by
  simp only [fieldMeshTerminal, PiLp.sub_apply, fieldStoppedTest,
    min_eq_right (hτ i).2, min_eq_left (hτ i).1, mul_zero, Real.toNNReal_zero]

/-- Individual value estimates can be read at stationary observations. -/
theorem window_value_transfer (P : Measure Ω) (μ : Measure (Config (Site R R) n))
    (q : Ω → Config (Site R R) n) (hq : MeasurePreserving q P μ)
    {θ A B D : ℝ} {V : (Site R R → Amb n) → ℝ} {τ : Fin J → ℝ}
    {Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n} (hY : ∀ f, ContDiff ℝ 1 (Y f))
    {f : Fin J → E2 → ℝ} (tests : SmoothWindowTests μ V θ A B D τ Y f)
    (i : Fin J) (j : Fin n) {t : ℝ} (ht : t ∈ Icc 0 (τ i)) :
    eLpNorm (fun o => tests.G (t, ambient (q o)) (finProdFinEquiv (i, j)) -
      Y (backwardProfile (τ i) (f i) t) (ambient (q o)) j) 2 P ≤ ENNReal.ofReal A := by
  have hc : Continuous (ambient : Config (Site R R) n → (Site R R → Amb n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hg : Continuous (fun q : Config (Site R R) n =>
      tests.G (t, ambient q) (finProdFinEquiv (i, j))) :=
    (PiLp.continuous_apply 2 _ _).comp (tests.smooth.continuous.comp (continuous_const.prodMk hc))
  have hy : Continuous (fun q : Config (Site R R) n =>
      Y (backwardProfile (τ i) (f i) t) (ambient q) j) :=
    (PiLp.continuous_apply 2 _ _).comp ((hY _).continuous.comp hc)
  change eLpNorm ((fun q => tests.G (t, ambient q) (finProdFinEquiv (i, j)) -
    Y (backwardProfile (τ i) (f i) t) (ambient q) j) ∘ q) 2 P ≤ _
  have hm : AEStronglyMeasurable (fun q => tests.G (t, ambient q) (finProdFinEquiv (i, j)) -
      Y (backwardProfile (τ i) (f i) t) (ambient q) j) μ := (hg.sub hy).aestronglyMeasurable
  rw [eLpNorm_comp_measurePreserving hm hq]
  exact tests.value i j t ht

theorem backwardProfile_release_eq (τ : ℝ) (f : E2 → ℝ) :
    backwardProfile τ f τ = f := by
  ext x
  simp [backwardProfile, planeHeat]

/-- Endpoint budgets for the paired tests. The separate releases allow the
two drift integrals to be bounded independently. -/
theorem paired_terminal_error (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Config (Site R R) n)) (q : ℝ≥0 → Ω → Config (Site R R) n)
    (hq : ∀ t, Measurable (q t)) (hqcont : ∀ o, Continuous (fun t => q t o))
    {θ T A B D : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (V : (Site R R → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n) (hY : ∀ f, ContDiff ℝ 1 (Y f))
    (f g : Fin J → E2 → ℝ) (τ σ : Fin J → ℝ)
    (hτ : ∀ i, τ i ∈ Icc 0 T) (hσ : ∀ i, σ i ∈ Icc 0 T)
    (tests : SmoothWindowTests μ V θ A B D (pairedFamily τ σ) Y (pairedFamily f g))
    (hm : ∀ t ∈ Icc 0 T, MeasurePreserving (q ((θ * t).toNNReal)) P μ)
    (X : Ω → EuclideanSpace ℝ (Fin J × Fin n)) (C₀ C₁ : ℝ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hStart : ∀ i j, eLpNorm (fun o =>
      Y (backwardProfile (τ i) (f i) 0) (ambient (q 0 o)) j -
        Y (backwardProfile (σ i) (g i) 0) (ambient (q 0 o)) j) 2 P ≤ ENNReal.ofReal C₀)
    (hEnd : ∀ i j, eLpNorm (fun o =>
      X o (i, j) - (Y (f i) (ambient (q ((θ * τ i).toNNReal) o)) j -
        Y (g i) (ambient (q ((θ * σ i).toNNReal) o)) j)) 2 P ≤ ENNReal.ofReal C₁) :
    eLpNorm (fun o => X o - pairDifference ((fieldSampleReindex (J + J) n).symm
      (fieldMeshTerminal θ T (coordinateRelease (pairedFamily τ σ)) V tests.G q o)))
      2 P ≤ ENNReal.ofReal (Real.sqrt ((J * n : ℕ) : ℝ) * (C₀ + C₁ + 4 * A + 2 * T * B)) := by
  let U := fieldMeshTerminal θ T (coordinateRelease (pairedFamily τ σ)) V tests.G q
  let Z := fun o => X o - pairDifference ((fieldSampleReindex (J + J) n).symm (U o))
  have hτs (i : Fin (J + J)) : pairedFamily τ σ i ∈ Icc 0 T := by
    apply Fin.addCases (motive := fun i => pairedFamily τ σ i ∈ Icc 0 T)
      (fun i => by simpa only [pairedFamily, Fin.addCases_left] using hτ i)
      (fun i => by simpa only [pairedFamily, Fin.addCases_right] using hσ i) i
  have hrel (i : Fin ((J + J) * n)) : coordinateRelease (pairedFamily τ σ) i ∈ Icc 0 T :=
    hτs (finProdFinEquiv.symm i).1
  have hmap0 : MeasurePreserving (q 0) P μ := by
    simpa using hm 0 ⟨le_rfl, hT⟩
  have hf (i : Fin (J + J)) (j : Fin n) (t : ℝ) (ht : t ∈ Icc 0 (pairedFamily τ σ i)) :
      eLpNorm (fun o => tests.G (t, ambient (q ((θ * t).toNNReal) o))
        (finProdFinEquiv (i, j)) -
        Y (backwardProfile (pairedFamily τ σ i) (pairedFamily f g i) t)
          (ambient (q ((θ * t).toNNReal) o)) j) 2 P ≤ ENNReal.ofReal A :=
    window_value_transfer P μ _ (hm t ⟨ht.1, ht.2.trans (hτs i).2⟩) hY tests i j ht
  have hdrift (i : Fin (J + J)) (j : Fin n) :
      eLpNorm (fun o => ∫ t in Icc 0 (pairedFamily τ σ i),
        let w := ambient (q ((θ * t).toNNReal) o)
        fderiv ℝ (fun s => tests.G (s, w) (finProdFinEquiv (i, j))) t 1 +
          θ * Bg.spinDiffusionGen V (fun w' => tests.G (t, w') (finProdFinEquiv (i, j))) w)
        2 P ≤ ENNReal.ofReal (T * B) :=
    (window_drift_integral P μ q hq hqcont hV tests i j (hτs i).1
      (fun t ht => hm t ⟨ht.1, ht.2.trans (hτs i).2⟩)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hτs i).2 hB))
  have hentry (ij : Fin J × Fin n) :
      eLpNorm (fun o => Z o ij) 2 P ≤ ENNReal.ofReal (C₀ + C₁ + 4 * A + 2 * T * B) := by
    let i := ij.1
    let j := ij.2
    let l := Fin.castAdd J i
    let r := Fin.natAdd J i
    let Q := pairedFamily τ σ
    let F := pairedFamily f g
    let endTest (k : Fin (J + J)) (o : Ω) :=
      tests.G (Q k, ambient (q ((θ * Q k).toNNReal) o)) (finProdFinEquiv (k, j))
    let startTest (k : Fin (J + J)) (o : Ω) :=
      tests.G (0, ambient (q 0 o)) (finProdFinEquiv (k, j))
    let endY (k : Fin (J + J)) (o : Ω) :=
      Y (F k) (ambient (q ((θ * Q k).toNNReal) o)) j
    let startY (k : Fin (J + J)) (o : Ω) :=
      Y (backwardProfile (Q k) (F k) 0) (ambient (q 0 o)) j
    let drift (k : Fin (J + J)) (o : Ω) :=
      ∫ t in Icc 0 (Q k),
        let w := ambient (q ((θ * t).toNNReal) o)
        fderiv ℝ (fun s => tests.G (s, w) (finProdFinEquiv (k, j))) t 1 +
          θ * Bg.spinDiffusionGen V (fun w' => tests.G (t, w') (finProdFinEquiv (k, j))) w
    have hEnd' : eLpNorm (fun o => X o ij - (endY l o - endY r o)) 2 P ≤
        ENNReal.ofReal C₁ := by
      simpa only [endY, Q, F, l, r, pairedFamily, Fin.addCases_left, Fin.addCases_right, i, j]
        using hEnd i j
    have hStart' : eLpNorm (startY l - startY r) 2 P ≤ ENNReal.ofReal C₀ := by
      simpa only [startY, Q, F, l, r, pairedFamily, Fin.addCases_left, Fin.addCases_right,
        Pi.sub_def]
        using hStart i j
    have hEndErr (k : Fin (J + J)) : eLpNorm (endTest k - endY k) 2 P ≤ ENNReal.ofReal A := by
      simpa only [endTest, endY, Q, F, backwardProfile_release_eq, Pi.sub_def] using
        hf k j (Q k) ⟨(hτs k).1, le_rfl⟩
    have hStartErr (k : Fin (J + J)) : eLpNorm (startTest k - startY k) 2 P ≤ ENNReal.ofReal A :=
      window_value_transfer P μ (q 0) hmap0 hY tests k j ⟨le_rfl, (hτs k).1⟩
    let z₁ := fun o => X o ij - (endY l o - endY r o)
    let z₂ := startY l - startY r
    let z₃ := (endTest l - endY l) - (endTest r - endY r)
    let z₄ := (startTest l - startY l) - (startTest r - startY r)
    let z₅ := drift l - drift r
    have heq : (fun o => Z o ij) = z₁ + z₂ - z₃ + z₄ + z₅ := by
      funext o
      simp only [Z, PiLp.sub_apply, pairDifference, reindex_coord]
      change X o ij - (U o (finProdFinEquiv (l, j)) - U o (finProdFinEquiv (r, j))) = _
      simp only [U, fieldMeshTerminal_coord q _ hrel, coordinateRelease, Equiv.symm_apply_apply]
      simp only [z₁, z₂, z₃, z₄, z₅, endTest, startTest, endY, startY, drift, Q, F,
        Pi.add_apply, Pi.sub_apply]
      ring
    rw [heq]
    have h₁ := add_lp_bound z₁ z₂ C₁ C₀ hC₁ hC₀ hEnd' hStart'
    have h₃ := sub_lp_bound _ _ A A hA hA (hEndErr l) (hEndErr r)
    have h₄ := sub_lp_bound _ _ A A hA hA (hStartErr l) (hStartErr r)
    have h₅ := sub_lp_bound _ _ (T * B) (T * B) (by positivity) (by positivity)
      (hdrift l j) (hdrift r j)
    have h₂ := sub_lp_bound _ _ (C₁ + C₀) (A + A) (by positivity) (by positivity) h₁ h₃
    have h₆ := add_lp_bound _ _ (C₁ + C₀ + (A + A)) (A + A) (by positivity) (by positivity)
      h₂ h₄
    have hsum := add_lp_bound _ _ _ _ (by positivity) (by positivity) h₆ h₅
    exact hsum.trans_eq (by congr 1; ring)
  have heq : Z = fun o =>
      (WithLp.toLp 2 (fun ij => Z o ij) : EuclideanSpace ℝ (Fin J × Fin n)) := by
    funext o
    rfl
  change eLpNorm Z 2 P ≤ _
  rw [heq]
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    fieldScalarPack_eLpNorm_le (fun ij o => Z o ij) _ (by positivity) hentry

end SigmaModel.FieldCouplingProof
