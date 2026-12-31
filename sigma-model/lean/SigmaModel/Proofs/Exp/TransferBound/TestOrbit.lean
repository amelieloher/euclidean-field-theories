module

public import SigmaModel.Proofs.Exp.TransferBound.OrbitTest
public import SigmaModel.Proofs.Exp.TransferBound.Sampling
public import SigmaModel.Proofs.Exp.TransferBound.Frames

/-!
# Local test re-centering for DensityTransferBound (L1507–L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open Set Filter ObsJets NormedSpace
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

theorem good_along_rotation (B : Finset G') (μ : Finset (Mark G G')) (I : Finset G)
    (V : Config G' n) {j : ℕ} (A : Fin j → G' → Skew n)
    (h : ∀ x ∈ I, wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ B ∧
      X.IsGood ⟨B, μ, V, fun y => X.parent V y⟩
        (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x})) :
    ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ x ∈ I,
      wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ B ∧
      X.IsGood ⟨B, μ, rotateSpins A z V, fun y => X.parent (rotateSpins A z V) y⟩
        (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x}) := by
  classical
  apply (eventually_all_finset I).mpr
  intro x hx
  let S := wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x}
  have hbond (e : EdgeOf G') (he : e ∈ X.T'.bondsIn S) :
      ∀ᶠ z in nhds (0 : Fin j → ℝ),
      Sum.inr (Sum.inr e) ∉ μ → ‖X.T'.diff (rotateSpins A z V) e‖ < 4 * X.u' := by
    by_cases hm : Sum.inr (Sum.inr e) ∈ μ
    · exact Filter.Eventually.of_forall fun _ h => False.elim (h hm)
    · have hc (y : G') : Continuous (fun z => (rotateSpins A z V y : Amb n)) := by
        simp_rw [← frameRotation_spin]
        exact (frameRotation_smooth A y (V y : Amb n) (r := 0)).continuous
      have hd : Continuous (fun z => ‖X.T'.diff (rotateSpins A z V) e‖) :=
        ((hc (X.T'.tip e)).sub (hc e.1)).norm
      have hzero (y : G') : (rotateSpins A 0 V y : Amb n) = V y := by
        rw [← frameRotation_spin, frameRotation_zero]
      have hval : ‖X.T'.diff (rotateSpins A 0 V) e‖ < 4 * X.u' := by
        change ‖(rotateSpins A 0 V (X.T'.tip e) : Amb n) - rotateSpins A 0 V e.1‖ < 4 * X.u'
        rw [hzero, hzero]
        exact (h x hx).2 e he hm
      exact (hd.continuousAt.eventually_lt continuousAt_const hval).mono fun _ hz _ => hz
  exact ((eventually_all_finset (X.T'.bondsIn S)).mpr hbond).mono fun z hz =>
    ⟨(h x hx).1, hz⟩

open Classical in
/-- Extend a skew field on the finite read set to all output sites. -/
def extendField (J : Finset G') (W : J → Skew n) : G' → Skew n :=
  fun y => if hy : y ∈ J then W ⟨y, hy⟩ else 0

omit [AddCommGroup G'] in
theorem extendField_sum {J : Finset G'} {j : ℕ} (W : Fin j → J → Skew n)
    (z : Fin j → ℝ) (y : G') :
    extendField J (fun a => ∑ i, z i • W i a) y = ∑ i, z i • extendField J (W i) y := by
  classical
  by_cases h : y ∈ J <;> simp [extendField, h]

private theorem composition_rotate {ι : Type} {j : ℕ} (A : Fin j → ι → Skew n)
    (x y : Fin j → ℝ) (W : ι → Skew n) (q : Config ι n) (i : ι)
    (h : exp (matrixEnd n (W i)) * exp (frameGenerator A i x) =
      exp (frameGenerator A i y)) :
    skewRot (W i) (rotateSpins A x q i) = rotateSpins A y q i := by
  apply Subtype.ext
  rw [skewRot_ambient, rotateSpins_ambient, rotateSpins_ambient, ← frameGenerator_apply,
    ← frameGenerator_apply]
  change (exp (matrixEnd n (W i)) * exp (frameGenerator A i x)) (q i : Amb n) =
    exp (frameGenerator A i y) (q i : Amb n)
  rw [h]

open Classical in
private def recenteredTest (J : Finset G') (H : Finset G)
    (Ψ : Config G' n → Config G n → 𝕜) (V : Config G' n) (q : Config G n)
    (W : J → Skew n) : 𝕜 :=
  Ψ (fun y => skewRot (extendField J W y) (V y))
    (fun x => if x ∈ H then q x else
      skewRot (extendField J W (X.T.blockOf X.g X.T' x)) (q x))

private theorem recenteredTest_pullback (J : Finset G') (H : Finset G)
    (Ψ : Config G' n → Config G n → 𝕜) (V : Config G' n) (q : Config G n)
    (k : ℕ) (W : Fin k → J → Skew n) :
    fieldPullback (recenteredTest X J H Ψ V q) W =
      fun a => Ψ (rotateSpins (fun i => extendField J (W i)) a V)
        (X.moveInput H (fun i => extendField J (W i)) a q) := by
  funext a
  simp only [fieldPullback, recenteredTest, extendField_sum]
  rfl

private theorem recenteredTest_bound (J : Finset G') (H : Finset G)
    (Ψ : Config G' n → Config G n → 𝕜) (V : Config G' n) (q : Config G n)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C) (hu : 0 < X.u')
    (hs : ∀ k (D : Fin k → G' → Skew n),
      ContDiffAt ℝ r (fun z => Ψ (rotateSpins D z V) (X.moveInput H D z q)) 0)
    (hb : ∀ k ≤ r, ∀ D : Fin k → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => Ψ (rotateSpins D z V) (X.moveInput H D z q)) 0
        (fun i => Pi.single i 1)‖ ≤ C)
    (D : ℝ)
    (hD : ∀ (f : (J → Skew n) → 𝕜) (C : ℝ), 0 ≤ C →
      (∀ k (A : Fin k → J → Skew n), ContDiffAt ℝ r (fieldPullback f A) 0) →
      (∀ k ≤ r, ∀ A : Fin k → J → Skew n,
        (∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
        ‖iteratedFDeriv ℝ k (fieldPullback f A) 0 (fun i => Pi.single i 1)‖ ≤ C) →
      LiftFlatScore.JetAt r f 0 (D * C)) :
    LiftFlatScore.JetAt r (recenteredTest X J H Ψ V q) 0 (D * C) := by
  classical
  apply hD _ C hC
  · intro k W
    rw [recenteredTest_pullback]
    exact hs _ _
  · intro k hk W hW
    rw [recenteredTest_pullback]
    apply hb k hk
    intro i y v
    by_cases hy : y ∈ J
    · rw [extendField, dite_eq_left hy]
      exact hW i ⟨y,hy⟩ v
    · simp only [extendField, dite_eq_right hy, Submodule.coe_zero, map_zero,
        LinearMap.zero_apply, norm_zero]
      exact mul_nonneg hu.le (norm_nonneg _)

open Classical in
private theorem moveInput_recenter {j : ℕ} (H : Finset G) (A : Fin j → G' → Skew n)
    (z z' : Fin j → ℝ) (W : G' → Skew n) (q : Config G n) (x : G)
    (h : exp (matrixEnd n (W (X.T.blockOf X.g X.T' x))) *
      exp (frameGenerator A (X.T.blockOf X.g X.T' x) z) =
      exp (frameGenerator A (X.T.blockOf X.g X.T' x) z')) :
    X.moveInput H A z' q x = if x ∈ H then X.moveInput H A z q x else
      skewRot (W (X.T.blockOf X.g X.T' x)) (X.moveInput H A z q x) := by
  classical
  by_cases hx : x ∈ H
  · simp [StepOn.moveInput, hx]
  · simp only [StepOn.moveInput, hx, ite_false]
    have h' : exp (matrixEnd n ((fun x => W (X.T.blockOf X.g X.T' x)) x)) *
      exp (frameGenerator (fun i x => A i (X.T.blockOf X.g X.T' x)) x z) =
      exp (frameGenerator (fun i x => A i (X.T.blockOf X.g X.T' x)) x z') := by
      simpa only [frameGenerator_apply] using h
    exact (composition_rotate (fun i x => A i (X.T.blockOf X.g X.T' x))
      z z' (fun x => W (X.T.blockOf X.g X.T' x)) q x h').symm

open Classical in
private theorem recenteredTest_agrees {j : ℕ} (B : Finset G') (μ : Finset (Mark G G'))
    (I₀ I : Finset G) (Ψ : Config G' n → Config G n → 𝕜) (V : Config G' n)
    (A : Fin j → G' → Skew n) (z z' : Fin j → ℝ) (q : Config G n)
    (hdepV : ∀ q, DependsOn (fun V' => Ψ V' q) (B : Set G'))
    (hdepq : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G))
    (J : Finset G') (hB : B ⊆ J) (hI : I.image (X.T.blockOf X.g X.T') ⊆ J)
    (W : J → Skew n)
    (hrel : ∀ y ∈ J, exp (matrixEnd n (extendField J W y)) *
      exp (frameGenerator A y z) = exp (frameGenerator A y z')) :
    Ψ (rotateSpins A z' V) (X.moveInput (I₀ ∪ X.fixed B μ) A z' q) =
      recenteredTest X J (I₀ ∪ X.fixed B μ) Ψ
        (rotateSpins A z V) (X.moveInput (I₀ ∪ X.fixed B μ) A z q) W := by
  classical
  unfold recenteredTest
  let V' := fun y => skewRot (extendField J W y) (rotateSpins A z V y)
  have hV (y : G') (hy : y ∈ B) : rotateSpins A z' V y = V' y :=
    (composition_rotate A z z' _ V y (hrel y (hB hy))).symm
  calc
    _ = Ψ V' (X.moveInput (I₀ ∪ X.fixed B μ) A z' q) := hdepV _ hV
    _ = _ := ?_
  apply hdepq
  intro x hx
  change x ∈ I ∪ X.fixed B μ at hx
  by_cases hheld : x ∈ I₀ ∪ X.fixed B μ
  · simp [StepOn.moveInput, hheld]
  · have hi : x ∈ I := (Finset.mem_union.mp hx).resolve_right
      fun hf => hheld (Finset.mem_union_right _ hf)
    exact moveInput_recenter X _ A z z' _ q x
      (hrel _ (hI (Finset.mem_image.mpr ⟨x,hi,rfl⟩)))

open Classical in
/-- Uniform local jets of the transported test. The finite input dependence is used
only to recenter its rotation coordinates. -/
theorem local_test_jets (B : Finset G') (μ : Finset (Mark G G')) (I₀ I : Finset G)
    (Ψ : Config G' n → Config G n → 𝕜) (V : Config G' n)
    (Good : Config G' n → Prop) (r j : ℕ) (A : Fin j → G' → Skew n)
    (hu : 0 < X.u') (hGood : ∀ᶠ z in nhds (0 : Fin j → ℝ), Good (rotateSpins A z V))
    (hdepV : ∀ q, DependsOn (fun V' => Ψ V' q) (B : Set G'))
    (hdepq : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G))
    (hs : ∀ V', Good V' → ∀ q k (D : Fin k → G' → Skew n),
      ContDiffAt ℝ r (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B μ) D z q)) 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ V', Good V' → ∀ q, ∀ k ≤ r, ∀ D : Fin k → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B μ) D z q)) 0 (fun i => Pi.single i 1)‖ ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ q : Config G n,
      LiftFlatScore.JetAt r (fun w => Ψ (rotateSpins A w V)
        (X.moveInput (I₀ ∪ X.fixed B μ) A w q)) z K := by
  let J := B ∪ I.image (X.T.blockOf X.g X.T')
  let A' : Fin j → J → Skew n := fun i y => A i y
  obtain ⟨L, hL, hL₀, hrel⟩ := exists_relativeLog A'
  obtain ⟨D, hD, htest⟩ := finite_field_jet (ι := J) (n := n) r X.u' hu
  let V' z := rotateSpins A z V
  let q' z q := X.moveInput (I₀ ∪ X.fixed B μ) A z q
  let P z q := recenteredTest X J (I₀ ∪ X.fixed B μ) Ψ (V' z) (q' z q)
  let F z q := Ψ (V' z) (q' z q)
  have hp : ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ q,
      LiftFlatScore.JetAt r (P z q) 0 (D * C) := by
    filter_upwards [hGood] with z hz q
    exact recenteredTest_bound X J _ Ψ (V' z) (q' z q) r C hC hu
      (hs _ hz _) (hb _ hz _) D htest
  have he : ∀ᶠ p in nhds ((0 : Fin j → ℝ), (0 : Fin j → ℝ)), ∀ q,
      F p.2 q = P p.1 q (L p) := by
    filter_upwards [hrel] with p hR q
    apply recenteredTest_agrees X B μ I₀ I Ψ V A p.1 p.2 q hdepV hdepq
      J Finset.subset_union_left Finset.subset_union_right (L p)
    intro y hy
    rw [extendField, dite_eq_left hy]
    simpa only [A', frameGenerator_apply] using hR ⟨y, hy⟩
  exact recentered_test_jet r F P L (D * C) (by positivity)
    (hL.of_le (by simp)) (Filter.Eventually.of_forall hL₀) hp he

end

end SigmaModel.DensityTransferBound


