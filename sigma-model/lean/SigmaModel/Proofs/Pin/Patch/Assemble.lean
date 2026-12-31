module

public import SigmaModel.Proofs.Pin.Patch.ExchangeTensor
public import SigmaModel.Proofs.Pin.Patch.PatchSmooth

/-! PinPatchTensor, L4517–L4526: assemble alternation, range, locality and smooth extension. -/

public section

namespace SigmaModel.PinPatch

open LiftOneProof LiftUncutSmoothProof Tools
open scoped Topology Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength

theorem local_alternating (J : ℕ) (H : Geometry D X i) (Hpath : LiftEdge.Patch D X i)
    (hside : (L : ℝ) ≤ s) (hu : UncutLocal D J)
    (S : PinSource (X.Grp (i + 1)) n) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) :
    PinAlternating (D.pinLocalTensor J X i q V S) := by
  classical
  have hs : 0 < s := by linarith [H.log]
  intro x y
  rw [entry, entry, dist_symm (X.per i) y.1 x.1]
  split_ifs with hd
  · simp
  rw [cutoff_symm D X i q V y.1 x.1]
  by_cases hχ : D.pinCutoff X i x.1 y.1 (s ^ 20) s (2*s) q V = 0
  · simp [hχ]
  have hw := cutoff_window D X i hs x.1 y.1 q V hχ
  have hw' := cutoff_window D X i hs y.1 x.1 q V (by
    rw [cutoff_symm D X i q V y.1 x.1]; exact hχ)
  have hc := coherent Hpath hside x.1 y.1 (le_of_not_gt hd) q V hw
  have hd' : (X.per i).dist y.1 x.1 ≤ s ^ 13 := by
    rw [dist_symm]; exact le_of_not_gt hd
  have hc' := coherent Hpath hside y.1 x.1 hd' q V hw'
  obtain ⟨E⟩ := exchange_exists H Hpath.period.2 x.1 y.1 (le_of_not_gt hd)
  rw [uncut_exchange E J hu q V _ _ hc hc' x.2 y.2 S]
  ring

theorem coefficients (J : ℕ) (H : Geometry D X i) (Hpath : LiftEdge.Patch D X i)
    (hside : (L : ℝ) ≤ s) (hn : 3 ≤ n) (hu : UncutLocal D J)
    (huncut : ∀ e S (x y : LiftLabel (AuxFine D) n) (p : Config (JointSite D) n),
      LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr) →
      ∃ G : AmbientPair D → ℝ,
        ContDiffAt ℝ (⊤ : ENat) G (Bg.ambientConfig p) ∧
        ∀ᶠ v in 𝓝 p, G (Bg.ambientConfig v) =
          D.pinUncutTensor J (v ∘ Sum.inl) (v ∘ Sum.inr) S x y) :
    PinPatchCoefficients D J X i := by
  classical
  have hs : 0 < s := by linarith [H.log]
  intro S
  refine ⟨fun q V => ?_, ?_⟩
  · have halt := local_alternating J H Hpath hside hu S q V
    exact ⟨halt, horizontal_of_alt H J q V S halt⟩
  intro x y
  refine ⟨entry_smooth_of_uncut D X i J Hpath hside hn huncut S x y, ?_, ?_, ?_⟩
  · intro q V hd
    rw [entry, ite_eq_left hd]
  · intro q V hfar
    by_cases hd : s ^ 13 < (X.per i).dist x.1 y.1
    · rw [entry, ite_eq_left hd]
    by_cases hχ : D.pinCutoff X i x.1 y.1 (s ^ 20) s (2*s) q V = 0
    · rw [entry, ite_eq_right hd, hχ, zero_mul]
    have hw := cutoff_window D X i hs x.1 y.1 q V hχ
    have hc := coherent Hpath hside x.1 y.1 (le_of_not_gt hd) q V hw
    have hz (S' : PinSource (AuxCoarse D) n)
        (hfar' : s ^ 13 < D.pinDiameter S' (auxAnchor D X i x.1) (secondSite D X i x.1 y.1)) :
        D.pinUncutTensor J (completeQ D X i x.1 y.1 q V) (completeV D X i x.1 y.1 V)
          S' (auxAnchor D X i x.1, x.2) (secondSite D X i x.1 y.1, y.2) = 0 :=
      hu.range S' (auxAnchor D X i x.1, x.2) (secondSite D X i x.1 y.1, y.2) hfar'
        (V ((X.per i).blockOf D.grid (X.per (i + 1)) x.1))
        (completeQ D X i x.1 y.1 q V) (completeV D X i x.1 y.1 V) hc
    cases S with
    | inl a => exact source_range_single H J x y a q V hfar hz
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      exact source_range_pair H J x y a b q V hfar hz
  · exact entry_congr H J S x y

end

end SigmaModel.PinPatch

