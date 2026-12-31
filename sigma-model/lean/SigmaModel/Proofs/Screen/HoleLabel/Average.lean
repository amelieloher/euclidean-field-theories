module

public import SigmaModel.Proofs.Screen.HoleLabel.TileCost
public import SigmaModel.Statements.Screen.Local
public import SigmaModel.Statements.Screen.Fixed
import SigmaModel.Proofs.Cluster.Geometry.Speed
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated estimates for ScreenHoleLabelEnergy

L5871–L5885. First average the conditional tile costs, then apply the
top-level ball estimate, the retained-level estimate or the slow-site estimate.
-/

public section

open MeasureTheory
open scoped ENNReal ENat

namespace SigmaModel.ScreenHoleLabelEnergy

open FormCalc Bg

variable {n t w : ℕ}

private theorem integrate_tiles {β : ℝ} {L J i j : ℕ} {B : ℕ → ℝ}
    (hTrace : TraceRatioBounds.Stmt) (hn : 3 ≤ n) (hβ : 0 < β)
    (hL : 2 ≤ L) (hi : i ≤ J) (hj : j ≤ J) (hBi : 1 ≤ B i) (hBj : 1 ≤ B j)
    (X Q : Finset (Site t w)) (b : Site t w) (hb : square b (L ^ j) ⊆ X)
    (hQX : ∀ a ∈ Q, square a (L ^ i) ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (hT : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    let W := traceWeight L j β (B j) b
    let T := (screenTraceBound L (L ^ J) J β B X μ).toReal
    let u := screenLog (L ^ J : ℕ) ((L : ℝ) ^ i)
    let v := screenLog (L ^ J : ℕ) ((L : ℝ) ^ j)
    let H := fun η => ∑ a ∈ Q, ((n : ℝ) - 1) * (square a (L ^ i)).card *
      (∫ q, traceWeight L i β (B i) a (glue X q η) ∂screenWeightedLaw β X η W)
    Integrable H μ ∧ (∫ η, H η ∂μ) ≤ ((n : ℝ) - 1) * T * u * v *
      (∑ a ∈ Q, (square a (L ^ i)).card : ℕ) := by
  intro W T u v H
  obtain ⟨hm, hw⟩ := traceWeight_bounds (n := n) hTrace hn hβ hL j hBj b
  let F (a : Site t w) := fun η =>
    ∫ q, traceWeight L i β (B i) a (glue X q η) ∂screenWeightedLaw β X η W
  have hF (a) (ha : a ∈ Q) : Integrable (F a) μ ∧ (∫ η, F a η ∂μ) ≤ T * u * v := by
    obtain ⟨hp, hpi⟩ := trace_product hTrace hn hβ hL hi hj hBi hBj X a b (hQX a ha) hb μ hT
    obtain ⟨hm', he⟩ := integral_weighted (by omega) X W (traceWeight L i β (B i) a)
      hm (fun q => (hw q).1) μ hμ hp
    exact ⟨hm', he.le.trans hpi⟩
  have hsum (a) (ha : a ∈ Q) : Integrable (fun η => ((n : ℝ) - 1) *
      (square a (L ^ i)).card * F a η) μ := (hF a ha).1.const_mul _
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨integrable_finsetSum _ hsum, ?_⟩
  unfold H
  rw [integral_finsetSum _ hsum]
  calc
    _ ≤ ∑ a ∈ Q, ((n : ℝ) - 1) * (square a (L ^ i)).card * (T * u * v) := by
      apply Finset.sum_le_sum
      intro a ha
      change (∫ η, _ * F a η ∂μ) ≤ _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hF a ha).2 (by positivity)
    _ = _ := by push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Integrated subdivision on one level, including any subcollection of the top tiles. -/
theorem averaged_tiles (hSub : CostSubWeighted.Stmt) (hScale : SpeedScale.Stmt)
    (hBoxCost : BoxCost.Stmt) (hTrace : TraceRatioBounds.Stmt)
    (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) {L J i j : ℕ} {B : ℕ → ℝ}
    (hL : 2 ≤ L) (hi : i ≤ J) (hj : j ≤ J) (hBi : 1 ≤ B i) (hBj : 1 ≤ B j)
    (X P Q : Finset (Site t w)) (b : Site t w) (hb : square b (L ^ j) ⊆ X)
    (hQ : Tiles (Q.biUnion fun a => square a (L ^ i)) (L ^ i) Q)
    (hQX : ∀ a ∈ Q, square a (L ^ i) ⊆ X ∧ Disjoint (square a (L ^ i)) P)
    (s : Site t w → ℝ) (hs : ∀ a ∈ Q, ∀ x ∈ square a (L ^ i), (L ^ i : ℕ) ≤ s x)
    (A : Fin n × Fin n) (hA : A ∈ planes n)
    (f : (X → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hfP : ∀ u v, (∀ x : X, (x : Site t w) ∈ P → u x = v x) → f u = f v)
    (hfW : ∀ η : Config (Site t w) n,
      traceWeight L j β (B j) b η = Real.exp (-f (fun x : X => (η x : Amb n))))
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (hT : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    let W := traceWeight L j β (B j) b
    let T := (screenTraceBound L (L ^ J) J β B X μ).toReal
    let u := screenLog (L ^ J : ℕ) ((L : ℝ) ^ i)
    let v := screenLog (L ^ J : ℕ) ((L : ℝ) ^ j)
    let D := Finset.univ.filter fun x : X => x.val ∈ Q.biUnion fun a => square a (L ^ i)
    let V := fun η => screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
      D (planeGen A.1 A.2)
    Integrable (fun η => minCost (fun x : X => s x / √β) (V η)) μ →
    ((L : ℝ) ^ i) ^ 2 * (∫ η, minCost (fun x : X => s x / √β) (V η) ∂μ) ≤
      ((n : ℝ) - 1) * T * u * v * ((Q.biUnion fun a => square a (L ^ i)).card : ℝ) := by
  intro W T u v D V hmem
  obtain ⟨_, hw⟩ := traceWeight_bounds (n := n) hTrace hn hβ hL j hBj b
  obtain ⟨hHi, hH⟩ := integrate_tiles hTrace hn hβ hL hi hj hBi hBj X Q b hb
    (fun a ha => (hQX a ha).1) μ hμ hT
  have hL₀ : 0 < L := by omega
  have he : (0 : ℝ) < (L : ℝ) ^ i := by positivity
  have h_glue (η : Config (Site t w) n) (q : Config X n) :
      W (glue X q η) = Real.exp (-f (ambient q)) := by
    dsimp only [W]
    rw [hfW]
    congr 2
    apply congrArg f
    funext x
    simp [glue, ambient, x.property]
  have hs' (η : Config (Site t w) n) :=
    subdivision hSub hScale hBoxCost hTrace hn hβ (L ^ i) (pow_pos hL₀ _)
      ((L : ℝ) ^ i / B i) (by positivity)
      (by push_cast; exact div_le_self he.le hBi) X P Q hQ hQX s hs η A hA W β
      (fun q => (hw q).2) f hf hfP (h_glue η)
  push_cast at hs'
  rw [← integral_const_mul]
  refine (integral_mono (hmem.const_mul _) hHi (fun η => ?_)).trans ?_
  · simpa only [traceWeight, V, D, W] using hs' η
  · rw [tiles_card hQ] at hH
    exact hH

end SigmaModel.ScreenHoleLabelEnergy
