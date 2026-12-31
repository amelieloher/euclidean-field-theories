module

public import SigmaModel.Proofs.Step.Long.Chart

/-! The order-sensitive chain rule on spin paths, for L1866–L1868.
The normal-chart estimate is taken from MovedLong in the input rotation units. -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore ObsJets
open scoped Matrix

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem rescale_path_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : D → F} {j : ℕ} (hf : ContDiffAt ℝ j f 0) (a : ℝ) :
    ‖iteratedFDeriv ℝ j (fun z => f (a • z)) 0‖ =
      |a| ^ j * ‖iteratedFDeriv ℝ j f 0‖ := by
  have he : iteratedFDeriv ℝ j (fun z => f (a • z)) 0 =
      a ^ j • iteratedFDeriv ℝ j f 0 := by
    ext v
    exact iterated_smul_precomp a hf v
  rw [he, norm_smul, Real.norm_eq_abs, abs_pow]

/-- If the derivatives of the spin path of order `j` cost `a ^ j` in the anchored
rotation units, the same powers are retained after applying the old term. -/
theorem geometric_path_budget (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G D 𝕜 : Type} [RCLike 𝕜]
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (I : Finset G) (w : G → ℝ) (q : D → Config G n)
      (f : Config G n → 𝕜) (N a : ℝ), 0 < a → 0 ≤ N →
      (∀ i, 0 < w i ∧ w i ≤ 1) → DependsOn f (I : Set G) →
      (∀ (m : ℕ) (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => f (rotateSpins A z (q 0))) 0) →
      (∀ m ≤ r, ∀ A : Fin m → G → Skew n,
        (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          w i * ‖v‖) →
        ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z (q 0))) 0
          (fun j => Pi.single j 1)‖ ≤ N) →
      (∀ i ∈ I, ContDiffAt ℝ r (fun z => (q z i : Amb n)) 0) →
      (∀ i ∈ I, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun z => (q z i : Amb n)) 0‖ ≤ w i * a ^ j) →
      ContDiffAt ℝ r (fun z => f (q z)) 0 ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun z => f (q z)) 0‖ ≤ C * N * a ^ j := by
  obtain ⟨C, hC, h⟩ := MovedLongAux.local_path_budget r
  refine ⟨C, hC, ?_⟩
  intro G D 𝕜 _ _ _ n I w q f N a ha hN hw hloc hsm hbound hq hder
  let Q := fun z : D => q (a⁻¹ • z)
  have hQ₀ : Q 0 = q 0 := by simp [Q]
  have hQsm (i : G) (hi : i ∈ I) : ContDiffAt ℝ r (fun z => (Q z i : Amb n)) 0 := by
    exact ((show ContDiffAt ℝ r (fun z => (q z i : Amb n)) (a⁻¹ • 0) by
      simpa using hq i hi).comp 0 (contDiffAt_id.const_smul _))
  have hQder (i : G) (hi : i ∈ I) (j : ℕ) (hj : j ≤ r) (hjp : 0 < j) :
      ‖iteratedFDeriv ℝ j (fun z => (Q z i : Amb n)) 0‖ ≤ 1 * w i := by
    change ‖iteratedFDeriv ℝ j (fun z => (q (a⁻¹ • z) i : Amb n)) 0‖ ≤ _
    rw [rescale_path_derivative ((hq i hi).of_le (by exact_mod_cast hj)),
      abs_of_pos (inv_pos.mpr ha)]
    calc
      _ ≤ a⁻¹ ^ j * (w i * a ^ j) :=
        mul_le_mul_of_nonneg_left (hder i hi j hj hjp) (by positivity)
      _ = _ := by rw [inv_pow]; field_simp
  have hQ := h I w Q 0 f N 1 hN le_rfl hw hloc
    (by simpa only [hQ₀] using hsm) (by simpa only [hQ₀] using hbound) hQsm hQder
  have he : (fun z => f (q z)) = fun z => f (Q (a • z)) := by
    funext z
    simp [Q, smul_smul, ha.ne']
  rw [he]
  refine ⟨(show ContDiffAt ℝ r (fun z => f (Q z)) (a • 0) by simpa using
    hQ.smooth).comp 0 (contDiffAt_id.const_smul _), fun j hj => ?_⟩
  rw [rescale_path_derivative (hQ.smooth.of_le (by exact_mod_cast hj)), abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left (hQ.norm_le j hj) (by positivity)).trans_eq (by ring)

end SigmaModel.Orbit
