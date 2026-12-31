module

public import SigmaModel.Proofs.Exp.TransferSmooth.Test
public import SigmaModel.Proofs.Exp.TransferSmooth.Noise

/-! Finite dependence and re-centering the moving test for `DensityTransferSmooth`
(L1487–L1491, L1507–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Filter ObsJets NormedSpace
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

open Classical in
@[expose] def fillFree (B : Finset G') (μ : Finset (Mark G G')) (V : Config G' n)
    (η : Config (X.fixed B μ) n) (q : Config (X.free B μ) n) : Config G n :=
  fun x => if hx : x ∈ X.free B μ then q ⟨x, hx⟩ else X.withFixed B μ V η x

open Classical in
@[expose] def heldSites (B : Finset G') (μ : Finset (Mark G G')) (I₀ : Finset G) :
    Finset (X.free B μ) :=
  Finset.univ.filter fun x => x.1 ∈ I₀

open Classical in
@[expose] def readBlocks (B : Finset G') (μ : Finset (Mark G G')) : Finset G' :=
  B ∪ (X.free B μ).image (X.T.blockOf X.g X.T')

open Classical in
@[expose] def extendSkew (J : Finset G') (W : J → Skew n) : G' → Skew n :=
  fun y => if hy : y ∈ J then W ⟨y, hy⟩ else 0

omit [AddCommGroup G'] in
theorem extendSkew_sum {J : Finset G'} {j : ℕ} (W : Fin j → J → Skew n)
    (z : Fin j → ℝ) (y : G') :
    extendSkew J (∑ i, z i • W i) y = ∑ i, z i • extendSkew J (W i) y := by
  classical
  by_cases hy : y ∈ J <;> simp [extendSkew, hy, Finset.sum_apply, Pi.smul_apply]

open Classical in
/-- Fixed spins and free spins form disjoint sets. -/
theorem fixed_not_free (B : Finset G') (μ : Finset (Mark G G')) {x : G}
    (hx : x ∈ X.fixed B μ) : x ∉ X.free B μ := by
  simp only [StepOn.fixed, StepOn.free, Finset.mem_filter] at hx ⊢
  exact fun h => h.2 hx.2

/-- The support guard is open along the output rotations, because it reads finitely many bonds. -/
theorem good_near (B : Finset G') (μ : Finset (Mark G G')) (I : Finset G)
    (V : Config G' n) {j : ℕ} (A : Fin j → G' → Skew n)
    (h : ∀ x ∈ I,
      wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ B ∧
      X.IsGood ⟨B, μ, V, fun y => X.parent V y⟩
        (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x})) :
    ∀ᶠ z in 𝓝 (0 : Fin j → ℝ), ∀ x ∈ I,
      wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ B ∧
      X.IsGood ⟨B, μ, rotateSpins A z V, fun y => X.parent (rotateSpins A z V) y⟩
        (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x}) := by
  classical
  apply (eventually_all_finset I).mpr
  intro x hx
  let E := X.T'.bondsIn (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x})
  have h' : ∀ e ∈ E, ∀ᶠ z in 𝓝 (0 : Fin j → ℝ),
      Sum.inr (Sum.inr e) ∉ μ → ‖X.T'.diff (rotateSpins A z V) e‖ < 4 * X.u' := by
    intro e he
    by_cases hmark : Sum.inr (Sum.inr e) ∈ μ
    · exact Eventually.of_forall fun _ h => False.elim (h hmark)
    · have hc (y : G') : Continuous (fun z : Fin j → ℝ => (rotateSpins A z V y : Amb n)) := by
        simp_rw [rotateSpins_ambient]
        exact ((rotationParam_smooth A y).continuous.clm_apply continuous_const)
      have hzero (y : G') : (rotateSpins A 0 V y : Amb n) = V y := by
        rw [rotateSpins_ambient, ← rotationParam, rotationParam_zero]
        rfl
      have hh : Continuous (fun z => ‖X.T'.diff (rotateSpins A z V) e‖) :=
        ((hc (X.T'.tip e)).sub (hc e.1)).norm
      have h₀ : ‖X.T'.diff (rotateSpins A 0 V) e‖ < 4 * X.u' := by
        change ‖(rotateSpins A 0 V (X.T'.tip e) : Amb n) - rotateSpins A 0 V e.1‖ < 4 * X.u'
        rw [hzero, hzero]
        exact (h x hx).2 e he hmark
      exact (hh.continuousAt.eventually_lt continuousAt_const h₀).mono fun _ hz _ => hz
  exact ((eventually_all_finset E).mpr h').mono fun z hz => ⟨(h x hx).1, hz⟩

private theorem skew_after_rotate {ι : Type} {j : ℕ} (A : Fin j → ι → Skew n)
    (z z' : Fin j → ℝ) (W : ι → Skew n) (q : Config ι n) (i : ι)
    (h : exp (matrixEnd n (W i : Matrix (Fin n) (Fin n) ℝ)) *
        rotationParam A z i = rotationParam A z' i) :
    skewRot (W i) (rotateSpins A z q i) = rotateSpins A z' q i := by
  apply Subtype.ext
  rw [skewRot_ambient, rotateSpins_ambient, rotateSpins_ambient]
  change (exp (matrixEnd n (W i : Matrix (Fin n) (Fin n) ℝ)) *
    rotationParam A z i) (q i) = rotationParam A z' i (q i)
  rw [h]

open Classical in
/-- Rotation jets of the test after reading the held and moving spins in fixed coordinates. -/
theorem stepTest_jets (B : Finset G') (μ : Finset (Mark G G')) (V : Config G' n)
    (η : Config (X.fixed B μ) n) (I₀ I : Finset G) (Ψ : Config G' n → Config G n → 𝕜)
    (r j : ℕ) (A : Fin j → G' → Skew n) (hu : 0 < X.u')
    (hI : I ⊆ X.free B μ)
    (hdepV : ∀ q, DependsOn (fun V' => Ψ V' q) (B : Set G'))
    (hdepq : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G))
    (Good : Config G' n → Prop)
    (hGood : ∀ᶠ z in 𝓝 (0 : Fin j → ℝ), Good (rotateSpins A z V))
    (hs : ∀ V', Good V' → ∀ q k (D : Fin k → G' → Skew n),
      ContDiffAt ℝ r (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B μ) D z q)) 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ V', Good V' → ∀ q, ∀ k ≤ r, ∀ D : Fin k → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B μ) D z q)) 0
        (fun i => Pi.single i 1)‖ ≤ C) :
    let T := fun x : X.free B μ => X.parent V x
    let R := fun z x => rotationIso (fun i (x : X.free B μ) =>
      A i (X.T.blockOf X.g X.T' x)) z x
    let F := fun z v => Ψ (rotateSpins A z V)
      (fillFree X B μ V η (fixedRead T (heldSites X B μ I₀) (R z) v))
    ∃ K ≥ 1, ∀ᶠ z in 𝓝 (0 : Fin j → ℝ), ∀ v,
      ContDiffAt ℝ r (F · v) z ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (F · v) z‖ ≤ K := by
  intro T R F
  let J := readBlocks X B μ
  let A' : Fin j → J → Skew n := fun i y => A i y
  obtain ⟨L, hL, heL, hL0⟩ := exists_relative_rotation A'
  let q := fun z v => fillFree X B μ V η (fixedRead T (heldSites X B μ I₀) (R z) v)
  let P := fun z v (W : J → Skew n) =>
    Ψ (fun y => skewRot (extendSkew J W y) (rotateSpins A z V y))
      (fun x => if x ∈ I₀ ∪ X.fixed B μ then q z v x else
        skewRot (extendSkew J W (X.T.blockOf X.g X.T' x)) (q z v x))
  have hp : ∀ᶠ z in 𝓝 (0 : Fin j → ℝ), ∀ v, ContDiffAt ℝ r (P z v) 0 ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (P z v) 0‖ ≤ C * max 1 (skewScale n X.u')⁻¹ ^ r := by
    filter_upwards [hGood] with z hz v
    have he (k : ℕ) (D : Fin k → J → Skew n) (w : Fin k → ℝ) :
        P z v (∑ i, w i • D i) =
          Ψ (rotateSpins (fun i => extendSkew J (D i)) w (rotateSpins A z V))
            (X.moveInput (I₀ ∪ X.fixed B μ) (fun i => extendSkew J (D i)) w (q z v)) := by
      simp only [P, rotateSpins, extendSkew_sum]
      rfl
    apply finite_skew_jet X.u' C hu hC
    · intro k D
      simpa only [he] using hs _ hz (q z v) k (fun i => extendSkew J (D i))
    · intro k hk D hD
      rw [show (fun w => P z v (∑ i, w i • D i)) =
        (fun w => Ψ (rotateSpins (fun i => extendSkew J (D i)) w (rotateSpins A z V))
          (X.moveInput (I₀ ∪ X.fixed B μ) (fun i => extendSkew J (D i)) w (q z v))) from
        funext (he k D)]
      apply hb _ hz (q z v) k hk
      intro i y w
      by_cases hy : y ∈ J
      · simpa only [extendSkew, hy, dite_true] using hD i ⟨y, hy⟩ w
      · simp only [extendSkew, hy, dite_false, Submodule.coe_zero, map_zero,
          LinearMap.zero_apply, norm_zero]
        exact mul_nonneg hu.le (norm_nonneg _)
  have he : ∀ᶠ p in 𝓝 ((0 : Fin j → ℝ), (0 : Fin j → ℝ)), ∀ v,
      F p.2 v = P p.1 v (L p) := by
    filter_upwards [heL] with p hpL v
    have hrel (y : G') (hy : y ∈ J) :
        exp (matrixEnd n (extendSkew J (L p) y : Matrix (Fin n) (Fin n) ℝ)) *
          rotationParam A p.1 y = rotationParam A p.2 y := by
      simpa only [extendSkew, hy, dite_true, A', rotationParam] using hpL ⟨y, hy⟩
    have hV (y : G') (hy : y ∈ B) :
        rotateSpins A p.2 V y =
          skewRot (extendSkew J (L p) y) (rotateSpins A p.1 V y) :=
      (skew_after_rotate A p.1 p.2 _ V y (hrel y (Finset.mem_union_left _ hy))).symm
    have hq (x : G) (hx : x ∈ I ∪ X.fixed B μ) :
        q p.2 v x = if x ∈ I₀ ∪ X.fixed B μ then q p.1 v x else
          skewRot (extendSkew J (L p) (X.T.blockOf X.g X.T' x)) (q p.1 v x) := by
      rcases Finset.mem_union.mp hx with hi | hf
      · have hx' := hI hi
        have hnf : x ∉ X.fixed B μ := fun hf => fixed_not_free X B μ hf hx'
        let a : X.free B μ := ⟨x, hx'⟩
        by_cases h0 : x ∈ I₀
        · simp [q, fillFree, hx', fixedRead, heldSites, h0]
        · simp only [q, fillFree, hx', dite_true, fixedRead, heldSites, Finset.mem_filter,
            Finset.mem_univ, true_and, h0, ite_false, Finset.mem_union, false_or, hnf]
          apply Subtype.ext
          simp only [rotSpin, skewRot_ambient, R, rotationIso_apply]
          change rotationParam A p.2 (X.T.blockOf X.g X.T' x) (chartSpin (T a) (v a) : Amb n) =
            (exp (matrixEnd n (extendSkew J (L p) (X.T.blockOf X.g X.T' x) :
              Matrix (Fin n) (Fin n) ℝ)) *
              rotationParam A p.1 (X.T.blockOf X.g X.T' x)) (chartSpin (T a) (v a) : Amb n)
          -- Applying the relative rotation identity to the original chart spin.
          have hm : X.T.blockOf X.g X.T' x ∈ J :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx', rfl⟩)
          rw [← hrel _ hm]
      · have hnf := fixed_not_free X B μ hf
        simp [q, fillFree, hnf, hf, StepOn.withFixed]
    change Ψ (rotateSpins A p.2 V) (q p.2 v) = _
    unfold P
    calc
      _ = Ψ (fun y => skewRot (extendSkew J (L p) y) (rotateSpins A p.1 V y)) (q p.2 v) :=
        hdepV _ hV
      _ = _ := hdepq _ hq
  exact recentered_jet r F P L (hL.of_le (by simp)) hL0 _
    (by positivity) hp he

end

end SigmaModel.TransferSmooth

