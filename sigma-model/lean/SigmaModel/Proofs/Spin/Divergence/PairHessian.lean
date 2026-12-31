module

public import SigmaModel.Proofs.Spin.Divergence.LocalDerivative
public import SigmaModel.Proofs.Spin.Divergence.PotentialSetup
public import SigmaModel.Proofs.Spin.Auxiliary.ChartJets

/-!
# Hessian of the quadratic kernel on clipped input coordinates

L3349–L3350. Off the diagonal, only the two ordered pairs connecting the
differentiated sites contribute to the mixed derivative.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore SpinAuxPotential

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

theorem clipCoord_translate_miss (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (x : X) (i : X × Fin n) (hi : i.1 ≠ x) (z : X × Fin n → ℝ) (t : ℝ) :
    clipCoord e (σ^20) x (z + t • Pi.single i 1) = clipCoord e (σ^20) x z := by
  apply (smul_right_injective (Amb n) (show (2*σ^20 : ℝ) ≠ 0 by positivity))
  dsimp only
  rw [clip_unscale e hσ,clip_unscale e hσ]
  congr 2
  apply Subtype.ext
  unfold spinChartProject
  congr 4
  funext j
  have he : (x,j) ≠ i := fun h => hi (congrArg Prod.fst h).symm
  simp [Pi.single_eq_of_ne he]

/-- Uniform mixed derivative bounds for clipped site products. -/
theorem clipped_pair_hessian (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type} [Fintype X] [DecidableEq X] (e : Sph n) (σ : ℝ) (_hσ : 1 ≤ σ)
      (K : X → X → ℝ) (z : X × Fin n → ℝ) (i j : X × Fin n), i.1 ≠ j.1 →
      |coordDeriv j (coordDeriv i (fun w => ∑ x : X, ∑ y : X,
        K x y * inner ℝ (clipCoord e (σ^20) x w) (clipCoord e (σ^20) y w))) z| ≤
        C * (|K i.1 j.1| + |K j.1 i.1|) := by
  obtain ⟨B,hB,hjet⟩ := clipCoord_jet n 2
  refine ⟨4*B^2,by positivity,?_⟩
  intro X _ _ e σ hσ K z i j hij
  let u := fun x (w : X × Fin n → ℝ) => clipCoord e (σ^20) x w
  let f := fun x y (w : X × Fin n → ℝ) => K x y * inner ℝ (u x w) (u y w)
  have hu (x : X) (w : X × Fin n → ℝ) : JetAt 2 (u x) w B := by
    simpa only [ContinuousLinearMap.id_apply] using
      hjet (ContinuousLinearMap.id ℝ (X × Fin n → ℝ))
        (ContinuousLinearMap.norm_id_le) e (σ^20) x w (one_le_pow₀ hσ)
  have hf (x y : X) (w : X × Fin n → ℝ) : JetAt 2 (f x y) w (|K x y| * (4*B^2)) := by
    have h := (hu x w).inner (hu y w)
    have h' := h.smul (K x y)
    simpa only [Real.norm_eq_abs, smul_eq_mul, show (2 : ℝ)^2 = 4 by norm_num,
      mul_assoc, pow_two] using h'
  have hs (x y : X) : ContDiff ℝ 2 (f x y) :=
    contDiff_iff_contDiffAt.mpr fun w => (hf x y w).smooth
  have hzero (x y : X) (hxy : ¬ (x = i.1 ∧ y = j.1) ∧ ¬ (x = j.1 ∧ y = i.1)) :
      coordDeriv j (coordDeriv i (f x y)) z = 0 := by
    have he : (i.1 ≠ x ∧ i.1 ≠ y) ∨ (j.1 ≠ x ∧ j.1 ≠ y) := by
      by_cases hix : i.1 = x
      · right
        exact ⟨fun hjx => hij (hix.trans hjx.symm),
          fun hjy => hxy.1 ⟨hix.symm,hjy.symm⟩⟩
      · by_cases hiy : i.1 = y
        · right
          exact ⟨fun hjx => hxy.2 ⟨hjx.symm,hiy.symm⟩,
            fun hjy => hij (hiy.trans hjy.symm)⟩
        · left
          exact ⟨hix,hiy⟩
    apply mixed_coordDeriv_zero _ (hs x y) i j z
    rcases he with h | h
    · left
      intro w t
      simp only [f,u,clipCoord_translate_miss e σ (zero_lt_one.trans_le hσ) x i h.1,
        clipCoord_translate_miss e σ (zero_lt_one.trans_le hσ) y i h.2]
    · right
      intro w t
      simp only [f,u,clipCoord_translate_miss e σ (zero_lt_one.trans_le hσ) x j h.1,
        clipCoord_translate_miss e σ (zero_lt_one.trans_le hσ) y j h.2]
  change |coordDeriv j (coordDeriv i (fun w => ∑ x, ∑ y, f x y w)) z| ≤ _
  rw [mixed_coordDeriv_sum Finset.univ _ (fun x _ => ContDiff.sum fun y _ => hs x y)]
  have he (x : X) : coordDeriv j (coordDeriv i (fun w => ∑ y, f x y w)) z =
      ∑ y, coordDeriv j (coordDeriv i (f x y)) z :=
    mixed_coordDeriv_sum Finset.univ (f x) (fun y _ => hs x y) i j z
  change |∑ x, coordDeriv j (coordDeriv i (fun w => ∑ y, f x y w)) z| ≤ _
  simp_rw [he]
  have hsum : (∑ x, ∑ y, coordDeriv j (coordDeriv i (f x y)) z) =
      coordDeriv j (coordDeriv i (f i.1 j.1)) z + coordDeriv j (coordDeriv i (f j.1 i.1)) z := by
    classical
    let A : Finset (X × X) := {(i.1,j.1),(j.1,i.1)}
    rw [← Fintype.sum_prod_type (fun p : X × X => coordDeriv j (coordDeriv i (f p.1 p.2)) z)]
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun p _ hp => ?_)]
    · dsimp only [A]
      rw [Finset.sum_insert (by simp [hij]),Finset.sum_singleton]
    · apply hzero p.1 p.2
      rcases p with ⟨x,y⟩
      simpa [A, Prod.mk.injEq] using hp
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  have h₁ := (coord_derivatives_of_jet _ z (hf i.1 j.1 z)).2.2 i j
  have h₂ := (coord_derivatives_of_jet _ z (hf j.1 i.1 z)).2.2 i j
  nlinarith only [h₁,h₂]

omit [DecidableEq X] in
theorem clipped_pair_sum_smooth (e : Sph n) (σ : ℝ) (hσ : 1 ≤ σ) (K : X → X → ℝ) :
    ContDiff ℝ 2 (fun w : X × Fin n → ℝ => ∑ x : X, ∑ y : X,
      K x y * inner ℝ (clipCoord e (σ^20) x w) (clipCoord e (σ^20) y w)) := by
  obtain ⟨B,hB,hjet⟩ := clipCoord_jet n 2
  have hu (x : X) : ContDiff ℝ 2 (fun w : X × Fin n → ℝ => clipCoord e (σ^20) x w) := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    have h := hjet (ContinuousLinearMap.id ℝ (X × Fin n → ℝ))
      ContinuousLinearMap.norm_id_le e (σ^20) x w (one_le_pow₀ hσ)
    simpa only [ContinuousLinearMap.id_apply] using
      h.smooth.of_le (show (2 : WithTop ENat) ≤ (2 : ℕ) by norm_num)
  exact ContDiff.sum fun x _ => ContDiff.sum fun y _ =>
    contDiff_const.mul ((hu x).inner ℝ (hu y))

end

end SigmaModel.SpinDivergence
