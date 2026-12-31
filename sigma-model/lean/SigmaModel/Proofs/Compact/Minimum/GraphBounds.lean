module

public import SigmaModel.Proofs.Compact.Minimum.RawBounds

/-!
# Local graph and observation derivative bounds (P2:L1039–1046, L1053).
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact LiftFlatScore

noncomputable section

variable {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)

theorem fine_local_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : JointArray g n) (x : g.X) (f : Amb n × Amb n → F)
    {a B C : ℝ} (ha : 0 ≤ a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0) (hx : predicted g φ K u.2 x ≠ 0)
    (hf : JetAt 4 f (pole g φ K u.2 x, ambientArray u.1 x) C)
    (ht : ∀ k : ℕ, 0 < k → k ≤ 4 → ∀ I : Fin k → JointLabels g n, ∀ j,
      ‖iteratedFDeriv ℝ k (fun u : JointArray g n => pole g φ K u.2 x) u
        (implicitDirection ∘ I)‖ ≤ B * Real.exp (-a * siteDist (g.index x) (jointLabel g (I j))))
    (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (I : Fin k → JointLabels g n) (j : Fin k) :
    ‖iteratedFDeriv ℝ k (fun u : JointArray g n => f
      (pole g φ K u.2 x, ambientArray u.1 x)) u (implicitDirection ∘ I)‖ ≤
        partitionBudget * C * B ^ 4 *
          Real.exp (-a * siteDist (g.index x) (jointLabel g (I j))) := by
  let _ := siteMetric g.coarse
  have hs : ContDiffAt ℝ 4 (fun u : JointArray g n => pole g φ K u.2 x) u :=
    ((pole_smooth g φ K u.2 hp x hx).comp u contDiff_snd.contDiffAt).of_le (by simp)
  let L : JointArray g n →L[ℝ] Amb n :=
    ((ContinuousLinearMap.proj x).comp ambientArray).comp (ContinuousLinearMap.fst ℝ _ _)
  have hL : ContDiffAt ℝ 4 (fun u : JointArray g n => ambientArray u.1 x) u :=
    L.contDiff.contDiffAt
  refine anchored_comp_four (g.index x) (jointLabel g) implicitDirection u f
    (fun u => (pole g φ K u.2 x, ambientArray u.1 x)) ha hB hC hf (hs.prodMk hL) ?_ k hk hk4 I j
  intro m hm hm4 J i
  rw [pair_deriv_norm _ (hs.of_le (by exact_mod_cast hm4)) (hL.of_le (by exact_mod_cast hm4))]
  apply max_le (ht m hm hm4 J i)
  apply (rawFine_bound g u x (a := a) m hm J i).trans
  exact le_mul_of_one_le_left (Real.exp_nonneg _) hB

theorem blockRead_bound (u : JointArray g n) (Y : g.Y) {a B N : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hp : ∀ Z, ambientArray u.2 Z ≠ 0)
    (hpred : ∀ x, predicted g φ K u.2 x ≠ 0)
    (hz : ∀ x, ‖tangentPart g φ K u x‖ < 1)
    (hQnonneg : ∀ x, 0 ≤ g.Q φ Y x) (hQle : ∀ x, g.Q φ Y x ≤ 1)
    (hN : ∑ x, Real.exp (-(a / 2) * siteDist Y (g.index x)) ≤ N)
    (k : ℕ) (_hk : k ≤ 4) (I : Fin k → JointLabels g n) (j : Fin k)
    (hgraph : ∀ x, ‖iteratedFDeriv ℝ k (fun u => graphRead g φ K u x) u
        (implicitDirection ∘ I)‖ ≤
      B * Real.exp (-a * siteDist (g.index x) (jointLabel g (I j)))) :
    ‖iteratedFDeriv ℝ k (fun u => blockRead g φ K u Y) u (implicitDirection ∘ I)‖ ≤
      B * N * Real.exp (-(a / 2) * siteDist Y (jointLabel g (I j))) := by
  let _ := siteMetric g.coarse
  have hQ (x : g.X) : |g.Q φ Y x| ≤ Real.exp (-a * siteDist Y (g.index x)) := by
    rw [abs_of_nonneg (hQnonneg x)]
    by_cases h : g.index x = Y
    · rw [h]
      simpa [siteDist] using hQle x
    · simp [Q_off_block g φ Y x h, Real.exp_nonneg]
  have h := weighted_sum_deriv Y (jointLabel g (I j)) g.index (fun x => g.Q φ Y x)
    (fun x u => graphRead g φ K u x) u k (implicitDirection ∘ I) ha hB
    (by norm_num : 0 ≤ (1 : ℝ))
    (fun x => (graphRead_smooth g φ K u hp x (hpred x) (hz x)).of_le (by simp))
    (fun x => by
      change |g.Q φ Y x| ≤ 1 * Real.exp (-a * siteDist Y (g.index x))
      simpa only [one_mul] using hQ x) hgraph hN
  change ‖iteratedFDeriv ℝ k (fun u => blockRead g φ K u Y) u (implicitDirection ∘ I)‖ ≤
    1 * B * N * Real.exp (-(a / 2) * siteDist Y (jointLabel g (I j))) at h
  simpa only [one_mul] using h

theorem observation_bound (u : JointArray g n) (Y : g.Y) {a B C : ℝ}
    (ha : 0 ≤ a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hp : ∀ Z, ambientArray u.2 Z ≠ 0)
    (hpred : ∀ x, predicted g φ K u.2 x ≠ 0)
    (hz : ∀ x, ‖tangentPart g φ K u x‖ < 1)
    (hf : JetAt 4 localObservation (inputSpin g u.2 Y, blockRead g φ K u Y) C)
    (hv : ∀ k : ℕ, 0 < k → k ≤ 4 → ∀ I : Fin k → JointLabels g n, ∀ j,
      ‖iteratedFDeriv ℝ k (fun u : JointArray g n => inputSpin g u.2 Y) u
        (implicitDirection ∘ I)‖ ≤ B * Real.exp (-a * siteDist Y (jointLabel g (I j))))
    (hm : ∀ k : ℕ, 0 < k → k ≤ 4 → ∀ I : Fin k → JointLabels g n, ∀ j,
      ‖iteratedFDeriv ℝ k (fun u => blockRead g φ K u Y) u (implicitDirection ∘ I)‖ ≤
        B * Real.exp (-a * siteDist Y (jointLabel g (I j))))
    (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (I : Fin k → JointLabels g n) (j : Fin k) :
    ‖iteratedFDeriv ℝ k (fun u => observationTerm g φ K u Y) u (implicitDirection ∘ I)‖ ≤
      partitionBudget * C * B ^ 4 * Real.exp (-a * siteDist Y (jointLabel g (I j))) := by
  let _ := siteMetric g.coarse
  have hs : ContDiffAt ℝ 4 (fun u : JointArray g n => inputSpin g u.2 Y) u :=
    ((inputSpin_smooth g u.2 Y (hp Y)).comp u contDiff_snd.contDiffAt).of_le (by simp)
  have hb : ContDiffAt ℝ 4 (fun u => blockRead g φ K u Y) u :=
    (blockRead_smooth g φ K u hp hpred hz Y).of_le (by simp)
  refine anchored_comp_four Y (jointLabel g) implicitDirection u localObservation
    (fun u => (inputSpin g u.2 Y, blockRead g φ K u Y)) ha hB hC hf (hs.prodMk hb) ?_ k hk hk4 I j
  intro m hm' hm4 J i
  rw [pair_deriv_norm _ (hs.of_le (by exact_mod_cast hm4)) (hb.of_le (by exact_mod_cast hm4))]
  exact max_le (hv m hm' hm4 J i) (hm m hm' hm4 J i)

theorem area_deriv_le_local (u : JointArray g n) (x : g.X) (b : ℝ) (hb : 1 ≤ b)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0) (hx : predicted g φ K u.2 x ≠ 0)
    (ht : ‖tangentPart g φ K u x‖ < 1) (k : ℕ) (d : Fin k → JointArray g n) :
    ‖iteratedFDeriv ℝ k (fun u => areaTerm g φ K b u x) u d‖ ≤
      ‖iteratedFDeriv ℝ k (fun u => localArea (pole g φ K u.2 x, ambientArray u.1 x)) u d‖ := by
  have he : (fun u : JointArray g n => areaTerm g φ K (1 / 2) u x) =
      (fun u => localArea (pole g φ K u.2 x, ambientArray u.1 x)) := by
    funext u
    unfold areaTerm localArea localTangent tangentPart
    norm_num
  have hs := (areaTerm_smooth g φ K (1 / 2) u hp x hx ht).of_le
    (by simp : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [he] at hs
  have he' : (fun u : JointArray g n => areaTerm g φ K b u x) =
      (1 / (2 * b) : ℝ) • (fun u => localArea (pole g φ K u.2 x, ambientArray u.1 x)) := by
    funext u
    simp only [areaTerm, localArea, tangentPart, localTangent, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he', iteratedFDeriv_const_smul_apply hs, smul_apply, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [div_le_iff₀ (by positivity)]; linarith)

end

end SigmaModel.CompactMinimumTools

