module

public import SigmaModel.Proofs.Mob.Radial.ReferenceMean
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Statements.Mob.Radial

/-!
# Reference tests along the continuation interval
L5173–L5184 and L5244–L5251. Translation invariance comes from the common
prediction recursion and covariance, with no choice depending on a period.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg MobRadialTranslation CostAngleChord

theorem reference_interval {n L k : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {g : ℕ → StepGrid} {Ag : ℕ → ℝ} {F : FormClass} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {b B : ℕ → ℝ} {A β : ℝ} {K : ℕ}
    (hn : 3 ≤ n) (hA : 0 ≤ A) (hg : g = fun _ => ordinaryGrid φ L)
    (hreg : ∀ i, (g i).IsRegular Ag) (hform : ∀ i, IsForm F (κ i))
    (htower : IsFreeTower g κ C)
    (hβ : B 0 = β) (hβpos : 0 < β)
    (hB : ∀ r ≤ k, 0 < B r)
    (T : SpinPredictionData n 1 g b 0)
    (aux : ∀ m, SpinAuxiliary L (spinRadius 1 (b (0+m))) n)
    (hnext : ∀ m < k, SpinNextTest C T aux m)
    (htest : SpinPredictionTests C B k A K T) :
    ∀ r ≤ k, ∃ (v : ℝ) (V : ReferenceTest (n := n) (l := 1)
        (S := spinWindow 0 (spinRadius 1 (b r))) A
        (fun y => A * spinDecay (euclNorm (y.1-0)))),
      0 < v ∧ |v-1| ≤ A/B r ∧
      ∀ (q : Config Lattice n) (z : Lattice),
        (mobAmplitude n β (B r))⁻¹ • spinCellMean (L^r) z none (fun x =>
          T.amplitude r x • T.test r x (fun y => q y.1)) =
          v • V.val (fun y => q (y.1+z)) := by
  have hg' i := (hreg i).1
  have hC i Z x y := ObsFold.cov_translate (hreg i) (hform i) (htower.cov i) Z x y
  have hH : ∃ e : Sph n, harmonic 1 (e : Amb n) ≠ 0 := by
    let e : Sph n := ⟨EuclideanSpace.single (⟨0,by omega⟩ : Fin n) 1,by simp⟩
    refine ⟨e,?_⟩
    rw [harmonic_one_eq,← norm_ne_zero_iff,LinearIsometryEquiv.norm_map]
    simp
  have h0 x := (htest 0 (Nat.zero_le _) x).2.2.1 rfl
  intro r hr
  have hratio x := (htest r (by simpa using hr) x).2.2.2.2.2.1
  have hBr := hB r hr
  have hs : 0 < mobAmplitude n β (B r) := by unfold mobAmplitude spinAmplitude; positivity
  refine normalized_reference (NeZero.pos L) hg hA hs (hB r hr) T
    (SpinPredictionTests.mono (by omega) htest) (fun x => ?_) (fun x z q => ?_)
    (fun x z => amplitude_translate hg' hg hC hH T aux h0 hnext r hr x z)
  · simpa [mobAmplitude,hβ] using hratio x
  · have h := tests_translate hg' hC hH T aux h0 k hnext r hr x z q
    have he : up g 0 r z = ((L:ℤ)^r) • z := by rw [hg,up_ordinary]
    rw [he] at h
    exact h

end SigmaModel.MobRadialBounds
