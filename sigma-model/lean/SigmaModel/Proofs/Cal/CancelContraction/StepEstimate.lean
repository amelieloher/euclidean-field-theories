module

public import SigmaModel.Proofs.Cal.CancelContraction.RelativeDerivative
public import SigmaModel.Proofs.Cal.CancelContraction.ClippedRemainderFacts
public import SigmaModel.Proofs.Cal.CancelContraction.Alignment
public import SigmaModel.Proofs.Cal.CancelContraction.HarmonicReadout
public import SigmaModel.Proofs.Cal.CancelAnalytic.Patch

/-!
# Bounds on the cutoff test in the residual law, P2:L4934–4956
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Bg MeasureTheory

variable {s : Schedule} {hs : s.Valid} {l m : ℕ} {i : Fin (s.J+1)}
    {x : s.LevelSite true i} {ε a C : ℝ} {S : SmoothTests s l} {χ : PassProfile 1 2}

private theorem tangent_of_skew {n : ℕ} {A : Amb n →L[ℝ] Amb n}
    (hA : SpinSkew A) (q : Sph n) : inner ℝ (q : Amb n) (A (q : Amb n)) = 0 := by
  have h := hA (q : Amb n) q
  rw [real_inner_comm] at h
  linarith

/-- Separate the common and relative rotations from the residual velocity error
in the directional derivative. -/
theorem clipped_pointwise_derivative
    (hε : 0 < ε) (ha : 0 ≤ a) (hC : 0 ≤ C) {k R : ℝ} (hk : 0 ≤ k)
    (q : Level s true i) (Z : s.LevelSite true i → Amb s.n)
    (hZ : ∀ z, inner ℝ (q z : Amb s.n) (Z z) = 0)
    (T : s.LevelSite true i → Amb s.n)
    (hT : ∀ b ∈ internalBonds hs i x m, ‖T b.1 - T b.tip‖ ≤ ε/2)
    (A : Amb s.n →L[ℝ] Amb s.n)
    (Am : s.LevelSite true i → Amb s.n →L[ℝ] Amb s.n)
    (hskew : ∀ z, SpinSkew (Am z))
    (hrel : ∀ z, let v := (Am z - A) (q z : Amb s.n)
      inner ℝ (q z : Amb s.n) v = 0 ∧ ‖v‖ ≤ k * siteDist z x)
    (hder : S.derivativeLe hs i x m ε a) :
    let G := fun w => fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i x m ε))
      (ambientConfig q) w
    (∀ w, (∀ z, inner ℝ (q z : Amb s.n) (w z) = 0) →
      ∀ M, 0 ≤ M → (∀ z ∈ ball x m, ‖w z‖ ≤ M) → ‖G w‖ ≤ C*a*M) →
    ‖G (fun z => A (q z))‖ ≤ R →
    ‖G Z‖ ≤ a*k + R +
      (8*C*a*k*m/ε) * (∑ z ∈ ball x m, ‖(q z : Amb s.n) - T z‖) +
      C*a * (∑ z ∈ ball x m, ‖Z z - Am z (q z)‖) := by
  have := s.levelNeZero hs true i
  classical
  intro G hglob hcomm
  let v := fun z => (Am z - A) (q z : Amb s.n)
  let e := fun z => Z z - Am z (q z : Amb s.n)
  have heq : Z = v + (fun z => A (q z : Amb s.n)) + e := by
    funext z
    simp only [Pi.add_apply, v, e, sub_apply]
    abel
  have hv := relative_derivative_le ha hε hk hC hder q T hT v
    (fun z => (hrel z).1) (fun z => (hrel z).2) (hglob v fun z => (hrel z).1)
  have he : ∀ z, inner ℝ (q z : Amb s.n) (e z) = 0 := by
    intro z
    rw [show e z = Z z - Am z (q z : Amb s.n) from rfl, inner_sub_right, hZ z,
      tangent_of_skew (hskew z), sub_self]
  have hvErr := hglob e he (∑ z ∈ ball x m, ‖e z‖) (by positivity)
    (fun z hz => Finset.single_le_sum (fun j _ => norm_nonneg (e j)) hz)
  calc
    ‖G Z‖ ≤ ‖G v‖ + ‖G (fun z => A (q z))‖ + ‖G e‖ := by
      conv_lhs => rw [heq]
      change ‖fderiv ℝ _ _ (v + _ + e)‖ ≤ _
      rw [map_add, map_add]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hv, hcomm, hvErr]

end SigmaModel.CalCancelContraction
