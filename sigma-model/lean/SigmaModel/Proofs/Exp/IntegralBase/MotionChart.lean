module

public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets
public import SigmaModel.Proofs.Exp.IntegralBase.ReadSets

/-! The chart-only spins turn with their parents in SelectionIntegralBase, L1494–L1496. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix
open Filter Set

private theorem skewRot_sqdist {n : ℕ} (A : Skew n) (v w : Sph n) :
    ‖(skewRot A v : Amb n) - (skewRot A w : Amb n)‖ ^ 2 =
      ‖(v : Amb n) - (w : Amb n)‖ ^ 2 := by
  let M := NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ)
  have hM : Mᵀ * M = 1 := by
    have hA : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = -(A : Matrix (Fin n) (Fin n) ℝ) := by
      have := skewAdjoint.mem_iff.mp A.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    dsimp [M]
    rw [← Matrix.exp_transpose, hA, Matrix.exp_neg]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  change ‖Matrix.toEuclideanLin M (v : Amb n) - Matrix.toEuclideanLin M (w : Amb n)‖ ^ 2 = _
  rw [← map_sub, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = x ⬝ᵥ x := fun x => by simp [dotProduct,sq]
  rw [h,h]
  change (M *ᵥ ((v : Amb n) - (w : Amb n)).ofLp) ⬝ᵥ
      (M *ᵥ ((v : Amb n) - (w : Amb n)).ofLp) = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hM, Matrix.vecMul_one]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')

open Classical in
theorem move_turnSq (I : Finset G) {j : ℕ} (A : Fin j → G' → Skew n)
    (z : Fin j → ℝ) (x : G) :
    X.turnSq (rotateSpins A z s.V) (X.moveInput I A z s.q) x =
      if x ∈ I then X.turnSq (rotateSpins A z s.V) s.q x else X.turnSq s.V s.q x := by
  by_cases hx : x ∈ I
  · simp [StepOn.turnSq, StepOn.moveInput, hx]
  · simp only [StepOn.turnSq,StepOn.moveInput,ite_eq_right hx,StepOn.parent,rotateSpins]
    exact skewRot_sqdist _ _ _

open Classical in
@[expose] noncomputable def movingChart {j : ℕ} (I : Finset G) (A : Fin j → G' → Skew n)
    (o : G') (z : Fin j → ℝ) : ℝ :=
  (∏ x ∈ chartSites X s.B s.m o,
    if x ∈ I then X.cutA (X.turnSq (rotateSpins A z s.V) s.q x)
    else X.cutA (X.turnSq s.V s.q x)) - 1

theorem movingChart_eq {j : ℕ} (I : Finset G) (A : Fin j → G' → Skew n)
    (o : G') (z : Fin j → ℝ) :
    X.factor {s with V := rotateSpins A z s.V, q := X.moveInput I A z s.q} (.chart o) =
      (movingChart X s I A o z : 𝕜) := by
  classical
  change (((∏ x ∈ chartSites X s.B s.m o,
    X.cutA (X.turnSq (rotateSpins A z s.V) (X.moveInput I A z s.q) x)) - 1 : ℝ) : 𝕜) = _
  apply congrArg (fun t : ℝ => (t : 𝕜))
  unfold movingChart
  apply congrArg (· - 1)
  apply Finset.prod_congr rfl
  intro x hx
  rw [move_turnSq X s I A z x]
  split <;> rfl

theorem movingChart_smooth {D : ℝ} (hcut : CutoffJets X s D) {j r : ℕ}
    (I : Finset G) (A : Fin j → G' → Skew n) (o : G') :
    ContDiffAt ℝ r (fun z => (movingChart X s I A o z : 𝕜)) 0 := by
  classical
  have hs : ContDiffAt ℝ r (movingChart X s I A o) 0 := by
    unfold movingChart
    apply ContDiffAt.sub _ contDiffAt_const
    apply contDiffAt_prod
    intro x hx
    by_cases hi : x ∈ I
    · simpa only [ite_eq_left hi] using ((hcut.cutA A x).1.of_le (by simp)).contDiffAt
    · simpa only [ite_eq_right hi] using (contDiffAt_const
        (c := X.cutA (X.turnSq s.V s.q x)) (x := (0 : Fin j → ℝ)))
  exact (cast_deriv (𝕜 := 𝕜) hs).1

theorem movingChart_bound {D : ℝ} (hcut : CutoffJets X s D) {j r : ℕ} (hr : r ≤ 8)
    (I : Finset G) (A : Fin j → G' → Skew n) (o : G')
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) :
    ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun z => (movingChart X s I A o z : 𝕜)) 0‖ ≤
      (D * (j + 1) * (X.free s.B s.m).card) ^ k := by
  classical
  let S := chartSites X s.B s.m o
  let f := fun x z => if x ∈ I then X.cutA (X.turnSq (rotateSpins A z s.V) s.q x)
    else X.cutA (X.turnSq s.V s.q x)
  have h01 (x : G) (z : Fin j → ℝ) : 0 ≤ f x z ∧ f x z ≤ 1 := by
    by_cases hi : x ∈ I
    · simpa [f,hi] using (hcut.cutA A x).2.1 z
    · simpa [f,hi,rotate_zero A s.V] using (hcut.cutA A x).2.1 0
  have hf (x : G) : ContDiffAt ℝ r (f x) 0 := by
    by_cases hi : x ∈ I
    · simpa [f,hi] using ((hcut.cutA A x).1.of_le (by simp)).contDiffAt
    · simp [f,hi,contDiffAt_const]
  have hb (x : G) (k : ℕ) (hk : k ≤ r) :
      ‖iteratedFDeriv ℝ k (f x) 0‖ ≤ 1 * (D * (j + 1)) ^ k := by
    by_cases hi : x ∈ I
    · simpa [f,hi] using (hcut.cutA A x).2.2 hA k (hk.trans hr)
    · have hconst := constant_bound (r := r) (x := (0 : Fin j → ℝ))
        (z := X.cutA (X.turnSq s.V s.q x)) (a := 1) (by
          simpa [f,hi,Real.norm_of_nonneg (show 0 ≤ X.cutA (X.turnSq s.V s.q x) from
            by simpa [f,hi] using (h01 x 0).1)] using (h01 x 0).2)
      refine (show ‖iteratedFDeriv ℝ k (f x) 0‖ ≤ 1 * 0 ^ k from by
        simpa only [f,ite_eq_right hi] using hconst.2 k hk).trans ?_
      gcongr
      positivity [hcut.one_le]
  obtain ⟨hs,hb'⟩ := product_deriv_bound (f := f) (a := fun _ => 1)
    (c := fun _ => D * (j + 1)) (r := r) (x := 0) S
    (fun _ _ => zero_le_one) (fun _ _ => by positivity [hcut.one_le])
    (fun x _ => hf x) (fun x _ => hb x)
  have hprod : 0 ≤ ∏ x ∈ S, f x 0 ∧ ∏ x ∈ S, f x 0 ≤ 1 :=
    ⟨Finset.prod_nonneg fun x _ => (h01 x 0).1, by
      simpa using Finset.prod_le_prod₀ (s := S) (g := fun _ => (1 : ℝ))
        (fun x _ => (h01 x 0).1) (fun x _ => (h01 x 0).2)⟩
  have hS : (S.card : ℝ) ≤ (X.free s.B s.m).card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hb'' (k : ℕ) (hk : k ≤ r) : ‖iteratedFDeriv ℝ k (fun z => ∏ x ∈ S, f x z) 0‖ ≤
      (D * (j + 1) * (X.free s.B s.m).card) ^ k := by
    refine (hb' k hk).trans ?_
    simp only [Finset.prod_const_one,one_mul,Finset.sum_const,nsmul_eq_mul]
    rw [mul_comm (S.card : ℝ)]
    exact pow_le_pow_left₀ (by positivity [hcut.one_le])
      (mul_le_mul_of_nonneg_left hS (by positivity [hcut.one_le])) _
  obtain ⟨hsm,hbsm⟩ := complement_deriv hs hprod hb''
  exact fun k hk => ((cast_deriv (𝕜 := 𝕜) hsm).2 k hk).trans_le (hbsm k hk)

theorem movingChart_zero_germ {j : ℕ} (I : Finset G) (A : Fin j → G' → Skew n)
    (o : G') (hu : 0 < X.u) (hK : 0 < X.Kc) (h : ¬ X.Fails s (.chart o)) :
    (fun z => (movingChart X s I A o z : 𝕜)) =ᶠ[nhds 0] fun _ => 0 := by
  classical
  let S := chartSites X s.B s.m o
  have hs (x : G) (hx : x ∈ S) : X.turnSq s.V s.q x < (X.Kc * X.u)^2 := by
    obtain ⟨hf,ho,hn⟩ := Finset.mem_filter.mp hx
    exact lt_of_not_ge fun hh => h ⟨x,hf,ho,hn,hh⟩
  obtain ⟨_,_,hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_,_,hone,_,_⟩ := hc ((X.Kc*X.u)^2) ((2*X.Kc*X.u)^2) (by
    have hp := mul_pos hK hu
    nlinarith [sq_pos_of_pos hp])
  have he : ∀ᶠ z : Fin j → ℝ in nhds 0, ∀ x ∈ S,
      X.turnSq (rotateSpins A z s.V) s.q x < (X.Kc*X.u)^2 := by
    refine (eventually_all_finset S).mpr fun x hx => ?_
    apply (turnSq_continuous X s A x).continuousAt.eventually_lt continuousAt_const
    simpa only [rotate_zero] using hs x hx
  filter_upwards [he] with z hz
  have hprod : ∏ x ∈ S,
      (if x ∈ I then X.cutA (X.turnSq (rotateSpins A z s.V) s.q x)
        else X.cutA (X.turnSq s.V s.q x)) = 1 := by
    apply Finset.prod_eq_one
    intro x hx
    split
    · exact hone _ (hz x hx).le
    · exact hone _ (hs x hx).le
  change (( (∏ x ∈ S, _) - 1 : ℝ) : 𝕜) = 0
  rw [hprod,sub_self,RCLike.ofReal_zero]

end SigmaModel.IntegralBase


