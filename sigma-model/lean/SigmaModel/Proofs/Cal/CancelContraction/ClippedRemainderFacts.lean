module

public import SigmaModel.Proofs.Cal.CancelContraction.ClippedRemainder
public import SigmaModel.Proofs.Compact.PassExtension.Rotation
public import SigmaModel.Proofs.Spin.Contraction.LawRotation
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence

/-!
# Locality, equivariance and the plateau of the clipped remainder, P2:L4950–4956
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Bg Set Filter
open scoped Topology

variable {s : Schedule} {hs : s.Valid} {l m : ℕ} {i₀ i₁ i : Fin (s.J+1)}
    {x : s.LevelSite true i} {mode : Option Bool} {ε B : ℝ} {S : SmoothTests s l}

theorem clippedRemainder_local (χ : PassProfile 1 2)
    (hreg : S.Regular hs mode i₀ i₁ m ε B) (h₀ : i₀ < i) (h₁ : i ≤ i₁) :
    ∀ q v, EqOn q v (ball x m) →
      clippedRemainder hs S χ i x m ε q = clippedRemainder hs S χ i x m ε v := by
  obtain ⟨_, hl, _⟩ := CalCancelAnalytic.remainder_regular S hreg i h₀ h₁ x
  intro q v he
  unfold clippedRemainder
  rw [hl q v he]
  congr 1
  unfold chordMask
  exact Finset.prod_congr rfl fun e h => by
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 h).2
    rw [he h₁, he h₂]

theorem clippedRemainder_aligned (χ : PassProfile 1 2)
    (hreg : S.Regular hs mode i₀ i₁ m ε B) (h₀ : i₀ < i) (h₁ : i ≤ i₁) (e : Sph s.n) :
    clippedRemainder hs S χ i x m ε (fun _ => e) = 0 := by
  obtain ⟨h, _, _⟩ := CalCancelAnalytic.remainder_regular S hreg i h₀ h₁ x
  simp only [clippedRemainder, h e, smul_zero]

theorem clippedRemainder_rotation (χ : PassProfile 1 2)
    (hreg : S.Regular hs mode i₀ i₁ m ε B) (h₀ : i₀ < i) (h₁ : i ≤ i₁) (hε : 0 < ε)
    (R : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) (q : Level s true i) :
    clippedRemainder hs S χ i x m ε (rotConfig R q) =
      tensorRot R (clippedRemainder hs S χ i x m ε q) := by
  have := s.levelNeZero hs true i
  let c := chordMask χ ε (internalBonds hs i x m) Prod.fst Bond.tip q
  have hrot : chordMask χ ε (internalBonds hs i x m) Prod.fst Bond.tip (rotConfig R q) = c := by
    apply Finset.prod_congr rfl
    intro e _
    change χ.f (chord (rotConfig R q) e / ε) = χ.f (chord q e / ε)
    rw [CompactPass.chord_rotate]
  unfold clippedRemainder
  rw [hrot]
  by_cases hq : cancelGood i x m ε q
  · have h := (hreg i h₀ h₁ x).2.2.2.2.2.1 q hq R
    have hn : 2 ≤ s.n := (by norm_num : 2 ≤ 3).trans hs.1
    obtain ⟨P, cH, hH⟩ := Harmonics.proof s.n l hn
    have hh : harmonic l (rotConfig R q x : Amb s.n) = tensorRot R (harmonic l (q x)) := by
      change harmonic l (rotSpin R (q x) : Amb s.n) = _
      rw [← (HarmonicDefs.proof s.n l P cH hH).2 (rotSpin R (q x)),
        ← (HarmonicDefs.proof s.n l P cH hH).2 (q x)]
      exact Harmonics.harmonic_rotate P cH hH R (q x)
    let L := SpinContraction.tensorRotationIsometry (l := l) R
    change c • (S.f i x (rotConfig R q) -
      S.coeff i x • harmonic l (rotConfig R q x : Amb s.n)) = L (c • S.remainder i x q)
    rw [map_smul, Cal.SmoothTests.remainder, map_sub, map_smul, h, hh]
    rfl
  · unfold cancelGood at hq
    push Not at hq
    obtain ⟨b, h₁, h₂, hb⟩ := hq
    have hmem : b ∈ internalBonds hs i x m :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂⟩
    have hb' : 2 * ε ≤ ‖(q b.1 : Amb s.n) - q b.tip‖ :=
      (show 2 * ε ≤ 3 * ε by linarith).trans hb.le
    have hz : c = 0 := chordMask_zero χ hε _ _ _ q hmem hb'
    change c • S.remainder i x (rotConfig R q) =
      SpinContraction.tensorRotationIsometry R (c • S.remainder i x q)
    rw [hz, zero_smul, zero_smul, map_zero]


end SigmaModel.CalCancelContraction
