module

public import SigmaModel.Proofs.Stiff.PredictionComparison.Source
public import SigmaModel.Proofs.Stiff.PredictionComparison.Sums
import SigmaModel.Proofs.Pred.Prediction.Average
import SigmaModel.Proofs.Compact.GridFacts.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The equation for the change of a column, for `GridPredictionComparison`
P2:L2897–2905, L2922–2924. The difference of the column of the actual kernel on the cut
partition and the column of the reference kernel on the translated regular partition solves
one equation with the precision of the reference kernel on the cut partition. -/

public section

namespace SigmaModel.GridPredictionComparison

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.PredSup

variable {φ : ℝ → ℝ} {g gbar : Grid}

/-- The action of the precision of the cut partition on a column of the translated regular
precision. -/
private theorem aligned_action (hφ : IsBump φ) (hg : g.Legal) (hbar : gbar.Legal)
    (hL80 : 80 ≤ g.L) (hL : gbar.L = g.L)
    (κ : Lattice → ℝ) (v q₀ : Lattice → ℝ) (Y : Lattice) {M : ℝ} (hv : ∀ z, |v z| ≤ M)
    (hA : ∀ x, HasSum (fun z => gbar.liftA φ (convKer κ) (x - shiftOf g Y) z *
      v (z + shiftOf g Y)) (q₀ x)) (x : Lattice) :
    HasSum (fun y => g.liftA φ (convKer κ) x y * v y)
      (q₀ x + (g.liftQ φ (g.liftIndex x) x * (∑' z, g.liftQ φ (g.liftIndex x) z * v z) -
        alignedQ g gbar φ Y (gbar.liftIndex (x - shiftOf g Y)) x *
          ∑' z, alignedQ g gbar φ Y (gbar.liftIndex (x - shiftOf g Y)) z * v z)) := by
  set τ := shiftOf g Y with hτ
  set X₁ := g.liftIndex x with hX₁
  set X₂ := gbar.liftIndex (x - τ) with hX₂
  have hbarL : 80 ≤ gbar.L := by omega
  have hA' : HasSum (fun y => gbar.liftA φ (convKer κ) (x - τ) (y - τ) * v y) (q₀ x) := by
    have h := (Equiv.subRight τ).hasSum_iff.2 (hA x)
    simpa only [Function.comp_def, Equiv.subRight_apply, sub_add_cancel] using h
  have hsum (w : Lattice → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : Summable w) :
      HasSum (fun z => w z * v z) (∑' z, w z * v z) := by
    refine (Summable.of_norm_bounded (hs.mul_right M) fun z => ?_).hasSum
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw z)]
    exact mul_le_mul_of_nonneg_left (hv z) (hw z)
  obtain ⟨_, hlift, hq0⟩ := CompactLiftGrid.proof φ hφ g hg (by omega)
  obtain ⟨_, hlift', hq0'⟩ := CompactLiftGrid.proof φ hφ gbar hbar (by omega)
  have h₁ := (hsum (g.liftQ φ X₁) (fun _ => hq0 _ _) (hlift X₁).2.summable).mul_left
    (g.liftQ φ X₁ x)
  have h₂ := (hsum (alignedQ g gbar φ Y X₂) (fun _ => hq0' _ _)
    ((Equiv.subRight τ).summable_iff.2 (hlift' X₂).2.summable)).mul_left
      (alignedQ g gbar φ Y X₂ x)
  refine ((hA'.add (h₁.sub h₂)).congr_fun fun y => ?_)
  have hg' : g.liftA φ (convKer κ) x y =
      convKer κ x y + g.liftQ φ X₁ x * g.liftQ φ X₁ y := by
    unfold Grid.liftA
    rw [← hX₁]
    split_ifs with h
    · rw [← h]
    · rw [show g.liftQ φ X₁ y = 0 from
        SigmaModel.Pred.Prediction.liftQ_eq_zero g φ (Ne.symm h), mul_zero]
  have hb' : gbar.liftA φ (convKer κ) (x - τ) (y - τ) =
      convKer κ x y + alignedQ g gbar φ Y X₂ x * alignedQ g gbar φ Y X₂ y := by
    have hc : convKer κ (x - τ) (y - τ) = convKer κ x y := by
      unfold convKer
      rw [sub_sub_sub_cancel_right]
    unfold Grid.liftA alignedQ
    rw [← hτ, ← hX₂, hc]
    split_ifs with h
    · rw [← h]
    · rw [show gbar.liftQ φ X₂ (y - τ) = 0 from
        SigmaModel.Pred.Prediction.liftQ_eq_zero gbar φ (Ne.symm h), mul_zero]
  rw [hg', hb']
  ring

/-- The change of the column, P2:L2905 and L2924: the change of the partition is the site
source and the change of the kernel is the divergence of an edge source. -/
theorem difference_solves (hφ : IsBump φ) (hg : g.Legal) (hbar : gbar.Legal)
    (hL80 : 80 ≤ g.L) (hL : gbar.L = g.L) (κ : Lattice → ℝ) (Kp : Lattice → Lattice → ℝ)
    (J : Edge → Edge → ℝ) (p₁ pb : Lattice → ℝ) (Y : Lattice) {B N rJ : ℝ}
    (hKp : ∀ y, Summable (fun z => |Kp y z|)) (hκ : RowMass (convKer κ) N)
    (hD : DivergenceForm (Kp - convKer κ) J) (hJ : RowMass J rJ)
    (h₁ : Solves (g.liftA φ Kp) p₁ (g.liftQ φ Y) 0)
    (hb : Solves (gbar.liftA φ (convKer κ)) pb (gbar.liftQ φ Y) 0)
    (hp₁ : ∀ y, |p₁ y| ≤ B) (hpb : ∀ y, |pb y| ≤ B) :
    Solves (g.liftA φ (convKer κ)) (fun y => p₁ y - pb (y - shiftOf g Y))
      (source g gbar φ Y fun y => pb (y - shiftOf g Y)) (-action J (grad p₁)) := by
  set τ := shiftOf g Y with hτ
  set v : Lattice → ℝ := fun y => pb (y - τ) with hv
  set w := action J (grad p₁) with hw
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp₁ 0)
  have hvsq : Summable (fun y => v y ^ 2) := (Equiv.subRight τ).summable_iff.2 hb.1
  refine ⟨?_, fun y => ?_⟩
  · refine ((h₁.1.mul_left 2).add (hvsq.mul_left 2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun y => ?_
    nlinarith only [sq_nonneg (p₁ y + v y)]
  have e₁ : HasSum (fun z => g.liftA φ Kp y z * p₁ z) (g.liftQ φ Y y) := by
    have h := h₁.2 y
    simpa only [div, Pi.zero_apply, sub_self, Finset.sum_const_zero, add_zero] using h
  have e₂ : HasSum (fun z => (Kp - convKer κ) y z * p₁ z) (div w y) := by
    have hrow : Summable (fun z => |(Kp - convKer κ) y z * p₁ z|) := by
      have hs := ((hKp y).add (hκ y).1).mul_right B
      refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => ?_
      rw [abs_mul]
      exact mul_le_mul (abs_sub _ _) (hp₁ z) (abs_nonneg _) (by positivity)
    have h := (Summable.of_abs hrow).hasSum
    have he : (∑' z, (Kp - convKer κ) y z * p₁ z) = div w y := divergence_action hD hJ hp₁ y
    rwa [he] at h
  have e₃ := aligned_action (g := g) (gbar := gbar) hφ hg hbar hL80 hL κ v
    (alignedQ g gbar φ Y Y) Y (M := B) (fun _ => hpb _) (fun y => by
      have h := hb.2 (y - shiftOf g Y)
      simp only [div, Pi.zero_apply, sub_self, Finset.sum_const_zero, add_zero] at h
      refine h.congr_fun fun z => ?_
      simp only [hv, ← hτ, add_sub_cancel_right]) y
  have hsum := (e₁.sub e₂).sub e₃
  have hval : ∀ z, (g.liftA φ Kp y z * p₁ z - (Kp - convKer κ) y z * p₁ z -
      g.liftA φ (convKer κ) y z * v z) = g.liftA φ (convKer κ) y z * (p₁ z - v z) := by
    intro z
    simp only [Grid.liftA, Pi.sub_apply]
    ring
  have htot : g.liftQ φ Y y - div w y -
      (alignedQ g gbar φ Y Y y +
        (g.liftQ φ (g.liftIndex y) y * (∑' z, g.liftQ φ (g.liftIndex y) z * v z) -
          alignedQ g gbar φ Y (gbar.liftIndex (y - shiftOf g Y)) y *
            ∑' z, alignedQ g gbar φ Y (gbar.liftIndex (y - shiftOf g Y)) z * v z)) =
      source g gbar φ Y v y + div (-w) y := by
    have e : div (-w) y = -div w y := by
      simp only [div, Pi.neg_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    unfold source
    ring
  rw [← htot]
  exact hsum.congr_fun fun z => (hval z).symm

end SigmaModel.GridPredictionComparison
