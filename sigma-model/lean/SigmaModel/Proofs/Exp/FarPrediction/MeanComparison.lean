module

public import SigmaModel.Proofs.Exp.FarPrediction.ProjectionJets
public import SigmaModel.Proofs.Exp.FarPrediction.WindowLinear

/-! The two tangent projections in the Gaussian centre of `FarPrediction` (L1390–L1395). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : E}

/-- A finite row sum whose coefficients have bounded absolute sum. -/
theorem jet_weighted {I : Type*} (S : Finset I) (a : I → ℝ) (f : I → E → F)
    {B C : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ S, PointJets 8 z B (f i))
    (hC : ∑ i ∈ S, |a i| ≤ C) :
    PointJets 8 z (C * B) (fun v => ∑ i ∈ S, a i • f i v) := by
  have h' := PointJets.finiteSum S (fun i hi => (h i hi).smul (a i))
  apply h'.weaken
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hC hB

variable {n : ℕ}

private theorem tang_smul' (e v : Amb n) (c : ℝ) : tang e (c • v) = c • tang e v := by
  simp only [tang, inner_smul_right, smul_sub, smul_smul]

private theorem tang_sum' {I : Type*} (S : Finset I) (e : Amb n) (v : I → Amb n) :
    tang e (∑ i ∈ S, v i) = ∑ i ∈ S, tang e (v i) := by
  simp [tang, inner_sum, Finset.sum_sub_distrib, Finset.sum_smul]

private theorem tang_sub' (e v w : Amb n) : tang e (v - w) = tang e v - tang e w := by
  simp [tang, inner_sub_right, sub_smul]
  abel

private theorem tang_idem (e : Sph n) (v : Amb n) : tang (e : Amb n) (tang e v) = tang e v := by
  have hi : inner ℝ (e : Amb n) (tang e v) = 0 := by
    simp [tang, inner_sub_right, inner_smul_right]
  change tang (e : Amb n) v - inner ℝ (e : Amb n) (tang e v) • (e : Amb n) = tang e v
  rw [hi, zero_smul, sub_zero]

/-- Replacing the inner projection by the projection at the readout costs a product of
the local variation and the size of the affine source. -/
theorem projection_mean_error {I : Type*} (S : Finset I) (C : I → ℝ)
    (p : I → E → Sph n) (e : E → Sph n) (f : I → E → Amb n)
    {A B D K : ℝ}
    (he : PointJets 8 z A (fun v => (e v : Amb n)))
    (hp : ∀ i ∈ S, PointJets 8 z A (fun v => (p i v : Amb n)))
    (hd : ∀ i ∈ S, PointJets 8 z D (fun v => (p i v : Amb n) - e v))
    (hf : ∀ i ∈ S, PointJets 8 z B (f i))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : ∑ i ∈ S, |C i| ≤ K) :
    PointJets 8 z ((1 + 65536 * A ^ 2) * (K * (131072 * A * B * D)))
      (fun v => tang (e v : Amb n) (∑ i ∈ S, C i • tang (p i v : Amb n) (f i v)) -
        tang (e v : Amb n) (∑ i ∈ S, C i • f i v)) := by
  have hsum := jet_weighted S C
    (fun i v => tang (p i v : Amb n) (f i v) - tang (e v : Amb n) (f i v))
    (by have := he.nonneg; positivity)
    (fun i hi => jet_tang_sub (hp i hi) he (hf i hi) (hd i hi)) hK
  have h := jet_tang he hsum
  have heq : (fun v => tang (e v : Amb n)
      (∑ i ∈ S, C i • tang (p i v : Amb n) (f i v)) -
        tang (e v : Amb n) (∑ i ∈ S, C i • f i v)) =
      fun v => tang (e v : Amb n)
        (∑ i ∈ S, C i • (tang (p i v : Amb n) (f i v) -
          tang (e v : Amb n) (f i v))) := by
    funext v
    simp only [tang_sum', tang_smul', tang_sub', tang_idem, Finset.sum_sub_distrib, smul_sub]
  rw [heq]
  exact h

/-- A zero coefficient needs no jet bound on the corresponding readout. -/
theorem jet_weighted_nonzero {I : Type*} (S : Finset I) (a : I → ℝ) (f : I → E → F)
    {B C : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ S, a i ≠ 0 → PointJets 8 z B (f i))
    (hC : ∑ i ∈ S, |a i| ≤ C) :
    PointJets 8 z (C * B) (fun v => ∑ i ∈ S, a i • f i v) := by
  classical
  let S' := S.filter fun i => a i ≠ 0
  have he : (fun v => ∑ i ∈ S, a i • f i v) = fun v => ∑ i ∈ S', a i • f i v := by
    funext v
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hzero : a i = 0 := by by_contra hh; exact hn (Finset.mem_filter.mpr ⟨hi, hh⟩)
    simp [hzero]
  rw [he]
  apply jet_weighted S' a f hB
  · intro i hi
    exact h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => abs_nonneg (a i))).trans hC

/-- Local source approximation is preserved by the selected adjoint and covariance.
All constants are literal products of the absolute row and column budgets. -/
theorem affine_source_error {I J : Type} (S : Finset I) (R : Finset J)
    (D : J → I → ℝ) (C : I → ℝ) (F : J → E → Amb n) (w : I → E → Amb n)
    {K H ε : ℝ} (_hK : 0 ≤ K) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hC : ∑ y ∈ S, |C y| ≤ K)
    (hD : ∀ y ∈ S, ∑ h ∈ R, |D h y| ≤ H)
    (hF : ∀ y ∈ S, C y ≠ 0 → ∀ h ∈ R, D h y ≠ 0 →
      PointJets 8 z ε (fun v => F h v - ∑ j ∈ S, D h j • w j v)) :
    PointJets 8 z (K * (H * ε))
      (fun v => (∑ y ∈ S, C y • ∑ h ∈ R, D h y • F h v) -
        (∑ y ∈ S, C y • ∑ h ∈ R, D h y • ∑ j ∈ S, D h j • w j v)) := by
  classical
  have he : (fun v => (∑ y ∈ S, C y • ∑ h ∈ R, D h y • F h v) -
      (∑ y ∈ S, C y • ∑ h ∈ R, D h y • ∑ j ∈ S, D h j • w j v)) =
      fun v => ∑ y ∈ S, C y • ∑ h ∈ R,
        D h y • (F h v - ∑ j ∈ S, D h j • w j v) := by
    funext v
    simp only [smul_sub, Finset.sum_sub_distrib]
  rw [he]
  apply jet_weighted_nonzero S C _ (mul_nonneg hH hε) _ hC
  intro y hy hn
  exact jet_weighted_nonzero R (fun h => D h y) _ hε (fun h hh hne => hF y hy hn h hh hne)
    (hD y hy)

end SigmaModel.FarPrediction
