module

public import SigmaModel.Proofs.Compact.Minimum.GridBounds
public import SigmaModel.Proofs.Compact.Minimum.ReadoutBounds
public import SigmaModel.Proofs.Compact.Minimum.LocalMaps

/-!
# Prediction derivative inputs, P2:L1029–1033, L1053.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact LiftFlatScore

noncomputable section

abbrev JointLabels (g : Grid) (n : ℕ) := (g.X × Fin n) ⊕ (g.Y × Fin n)

variable {n : ℕ} (g : Grid)

theorem linear_deriv_bound {E F J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (p : E) (d : J → E) (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (h : ∀ j, ‖L (d j)‖ ≤ B j) (k : ℕ) (hk : 0 < k) (I : Fin k → J) (j : Fin k) :
    ‖iteratedFDeriv ℝ k L p (d ∘ I)‖ ≤ B (I j) := by
  rcases k with _ | k
  · omega
  rcases k with _ | k
  · rw [iteratedFDeriv_one_apply, L.fderiv, show j = 0 by omega]
    exact h _
  · rw [iteratedFDeriv_succ_apply_right]
    simp [L.fderiv, iteratedFDeriv_succ_const, hB]

theorem rawFine_bound (u : JointArray g n) (x : g.X) {a : ℝ}
    (k : ℕ) (hk : 0 < k) (I : Fin k → JointLabels g n) (j : Fin k) :
    ‖iteratedFDeriv ℝ k (fun u : JointArray g n => ambientArray u.1 x) u
      (implicitDirection ∘ I)‖ ≤ Real.exp (-a * siteDist (g.index x) (jointLabel g (I j))) := by
  let L : JointArray g n →L[ℝ] Amb n :=
    ((ContinuousLinearMap.proj x).comp ambientArray).comp (ContinuousLinearMap.fst ℝ _ _)
  change ‖iteratedFDeriv ℝ k L u (implicitDirection ∘ I)‖ ≤ _
  apply linear_deriv_bound L u implicitDirection
    (fun J => Real.exp (-a * siteDist (g.index x) (jointLabel g J)))
    (fun _ => Real.exp_nonneg _) _ k hk I j
  intro J
  rcases J with ⟨y, i⟩ | ⟨Y, i⟩
  · change ‖ambientArray (Pi.single (y, i) 1) x‖ ≤ _
    rw [ambientArray_single]
    by_cases h : x = y
    · subst y
      simp [jointLabel, siteDist]
    · simp [h, Real.exp_nonneg]
  · change ‖ambientArray (0 : FineArray g n) x‖ ≤ _
    simp [Real.exp_nonneg]

theorem rawCoarse_bound (u : JointArray g n) (Y : g.Y) {a : ℝ}
    (k : ℕ) (hk : 0 < k) (I : Fin k → JointLabels g n) (j : Fin k) :
    ‖iteratedFDeriv ℝ k (fun u : JointArray g n => ambientArray u.2 Y) u
      (implicitDirection ∘ I)‖ ≤ Real.exp (-a * siteDist Y (jointLabel g (I j))) := by
  let L : JointArray g n →L[ℝ] Amb n :=
    ((ContinuousLinearMap.proj Y).comp ambientArray).comp (ContinuousLinearMap.snd ℝ _ _)
  change ‖iteratedFDeriv ℝ k L u (implicitDirection ∘ I)‖ ≤ _
  apply linear_deriv_bound L u implicitDirection
    (fun J => Real.exp (-a * siteDist Y (jointLabel g J)))
    (fun _ => Real.exp_nonneg _) _ k hk I j
  intro J
  rcases J with ⟨x, i⟩ | ⟨Z, i⟩
  · change ‖ambientArray (0 : CoarseArray g n) Y‖ ≤ _
    simp [Real.exp_nonneg]
  · change ‖ambientArray (Pi.single (Z, i) 1) Y‖ ≤ _
    rw [ambientArray_single]
    by_cases h : Y = Z
    · subst Z
      simp [jointLabel, siteDist]
    · simp [h, Real.exp_nonneg]

theorem inputSpin_bound (u : JointArray g n) (Y : g.Y) {a C : ℝ} (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hhat : JetAt 4 hat (ambientArray u.2 Y) C)
    (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (I : Fin k → JointLabels g n) (j : Fin k) :
    ‖iteratedFDeriv ℝ k (fun u : JointArray g n => inputSpin g u.2 Y) u
      (implicitDirection ∘ I)‖ ≤
      partitionBudget * C * Real.exp (-a * siteDist Y (jointLabel g (I j))) := by
  let _ := siteMetric g.coarse
  let f : JointArray g n →L[ℝ] Amb n :=
    ((ContinuousLinearMap.proj Y).comp ambientArray).comp (ContinuousLinearMap.snd ℝ _ _)
  have h := anchored_comp_four Y (jointLabel g) implicitDirection u hat f
    (B := 1) (a := a) ha le_rfl hC hhat f.contDiff.contDiffAt
    (fun m hm _ L i => by
      change ‖iteratedFDeriv ℝ m (fun u : JointArray g n => ambientArray u.2 Y) u
        (implicitDirection ∘ L)‖ ≤ 1 * Real.exp (-a * siteDist Y (jointLabel g (L i)))
      simpa only [one_mul] using rawCoarse_bound g u Y (a := a) m hm L i) k hk hk4 I j
  change ‖iteratedFDeriv ℝ k (fun u : JointArray g n => inputSpin g u.2 Y) u
      (implicitDirection ∘ I)‖ ≤ partitionBudget * C * 1 ^ 4 *
        Real.exp (-a * siteDist Y (jointLabel g (I j))) at h
  simpa only [one_pow, mul_one] using h

theorem predicted_bound (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (u : JointArray g n)
    (x : g.X) {a B C N : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hP : ∀ Y, |g.P φ K x Y| ≤ C * Real.exp (-a * siteDist (g.index x) Y))
    (hN : ∑ Y, Real.exp (-(a / 2) * siteDist (g.index x) Y) ≤ N)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0)
    (k : ℕ) (_hk : k ≤ 4) (I : Fin k → JointLabels g n) (j : Fin k)
    (hinput : ∀ Y, ‖iteratedFDeriv ℝ k (fun u : JointArray g n => inputSpin g u.2 Y) u
        (implicitDirection ∘ I)‖ ≤ B * Real.exp (-a * siteDist Y (jointLabel g (I j)))) :
    ‖iteratedFDeriv ℝ k (fun u : JointArray g n => predicted g φ K u.2 x) u
      (implicitDirection ∘ I)‖ ≤
      C * B * N * Real.exp (-(a / 2) * siteDist (g.index x) (jointLabel g (I j))) := by
  let _ := siteMetric g.coarse
  have hs (Y : g.Y) : ContDiffAt ℝ k (fun u : JointArray g n => inputSpin g u.2 Y) u :=
    ((inputSpin_smooth g u.2 Y (hp Y)).comp u contDiff_snd.contDiffAt).of_le (by simp)
  have he := weighted_sum_deriv (g.index x) (jointLabel g (I j)) (id : g.Y → g.Y)
    (g.P φ K x) (fun Y (u : JointArray g n) => inputSpin g u.2 Y) u k
    (implicitDirection ∘ I) ha hB hC hs hP hinput hN
  exact he

theorem pole_bound (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (u : JointArray g n)
    (x : g.X) {a B C : ℝ} (ha : 0 ≤ a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hp : ∀ Y, ambientArray u.2 Y ≠ 0)
    (hhat : JetAt 4 hat (predicted g φ K u.2 x) C)
    (hpred : ∀ k : ℕ, 0 < k → k ≤ 4 → ∀ I : Fin k → JointLabels g n, ∀ j,
      ‖iteratedFDeriv ℝ k (fun u : JointArray g n => predicted g φ K u.2 x) u
        (implicitDirection ∘ I)‖ ≤ B * Real.exp (-a * siteDist (g.index x) (jointLabel g (I j))))
    (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (I : Fin k → JointLabels g n) (j : Fin k) :
    ‖iteratedFDeriv ℝ k (fun u : JointArray g n => pole g φ K u.2 x) u
      (implicitDirection ∘ I)‖ ≤
      partitionBudget * C * B ^ 4 * Real.exp (-a * siteDist (g.index x) (jointLabel g (I j))) := by
  let _ := siteMetric g.coarse
  exact anchored_comp_four (g.index x) (jointLabel g) implicitDirection u
    hat (fun u => predicted g φ K u.2 x) ha hB hC hhat
    (((predicted_smooth g φ K u.2 hp x).comp u contDiff_snd.contDiffAt).of_le (by simp))
    hpred k hk hk4 I j

end

end SigmaModel.CompactMinimumTools
