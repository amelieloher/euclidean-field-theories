module

public import SigmaModel.Proofs.Count.TransferSmooth.Gather
public import SigmaModel.Proofs.Step.RawAway.Bounds
public import SigmaModel.Proofs.Step.ChangeBounds.Affine

/-! Term-family calculus for restoration bounds, L2116–L2126. -/

public section

namespace SigmaModel

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r M : ℕ} {u s A B : ℝ} {F H : TermFamily 𝕜 n G}

namespace TermFamily

/-- Subtraction preserves the tested locality conditions. -/
theorem IsLocal.sub (hf : F.IsLocal T r u) (hh : H.IsLocal T r u) :
    (F - H).IsLocal T r u := by
  constructor
  · intro o P E h
    by_cases hz : F o P E = 0
    · apply hh.supp
      intro hH
      apply h
      simp [Pi.sub_apply, hz, hH]
    · exact hf.supp o P E hz
  · intro o P E q q' hq
    change F o P E q - H o P E q = F o P E q' - H o P E q'
    rw [hf.isLocal o P E hq, hh.isLocal o P E hq]
  · intro o P E g q
    change F o P E (rotConfig g q) - H o P E (rotConfig g q) =
      F o P E q - H o P E q
    rw [hf.invariant, hh.invariant]
  · intro o P E q hq m Z
    exact (hf.smooth o P E q hq m Z).sub (hh.smooth o P E q hq m Z)

/-- Decreasing the tested derivative order preserves locality. -/
theorem IsLocal.of_order {r' : ℕ} (hf : F.IsLocal T r u) (hr : r' ≤ r) :
    F.IsLocal T r' u :=
  ⟨hf.supp, hf.isLocal, hf.invariant, fun o P E q hq m Z =>
    (hf.smooth o P E q hq m Z).of_le (by exact_mod_cast hr)⟩

/-- Gather preserves locality and smoothness at positive ball radius. -/
theorem IsLocal.gather (hf : F.IsLocal T r u) (hM : 0 < M) :
    (F.gather T M).IsLocal T r u := by
  constructor
  · intro o P E h
    by_cases hin : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o)
    · by_cases he : P = T.ball M o ∧ E = T.bondsIn (T.ball M o)
      · rw [he.1, he.2]
        exact Tools.ball_key_support T hM o
      · exact (h (by funext q; simp [TermFamily.gather, hin, he])).elim
    · apply hf.supp
      intro hz
      apply h
      funext q
      simp [TermFamily.gather, hin, hz]
  · intro o P E q q' hq
    unfold TermFamily.gather
    split_ifs with hin he
    · apply Finset.sum_congr rfl
      intro Q hQ
      apply Finset.sum_congr rfl
      intro Z hZ
      apply hf.isLocal
      intro x hx
      exact hq x (by
        change x ∈ T.sites E
        rw [he.2]
        exact Finset.mem_of_subset (by
          unfold Periods.sites
          exact Finset.union_subset_union
            (Finset.image_subset_image (Finset.mem_powerset.mp hZ))
            (Finset.image_subset_image (Finset.mem_powerset.mp hZ))) hx)
    · rfl
    · exact hf.isLocal o P E hq
  · intro o P E g q
    unfold TermFamily.gather
    split_ifs
    · simp only [hf.invariant]
    · rfl
    · exact hf.invariant o P E g q
  · exact CountTransfer.gather_smooth hf.smooth

end TermFamily

namespace RestoreBoundsAux

variable (R : Restoration 𝕜 n)

/-- The affine line is smooth for every local term at positive threshold. -/
theorem affine_smooth {F : TermFamily 𝕜 n Lattice} {r : ℕ}
    (hF : F.IsLocal Periods.plane r R.u) (hu : 0 < R.u) (hr : 2 ≤ r)
    (μ : Fin 2) (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    ContDiffAt ℝ 2
      (fun t : ℝ => F Y P E (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) 0 := by
  exact (RawBulkTests.angleLine_contDiffAt R.frame _
    (hF.smooth Y P E _ (by
      intro e he
      simpa [Periods.diff] using (show 0 < 4 * R.u by positivity)) 1)).of_le
      (by exact_mod_cast hr)

/-- Subtraction of affine tests on two differentiable affine lines. -/
theorem testSlope_sub (μ : Fin 2) (Y : Lattice) (f g : Config Lattice n → 𝕜)
    (hf : ContDiffAt ℝ 2
      (fun t : ℝ => f (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) 0)
    (hg : ContDiffAt ℝ 2
      (fun t : ℝ => g (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) 0) :
    R.testSlope μ Y (f - g) = R.testSlope μ Y f - R.testSlope μ Y g := by
  exact iteratedDeriv_sub hf hg

/-- Finite sums commute with affine extraction. -/
theorem testSlope_sum {I : Type} (S : Finset I) (μ : Fin 2) (Y : Lattice)
    (f : I → Config Lattice n → 𝕜)
    (hf : ∀ i ∈ S, ContDiffAt ℝ 2
      (fun t : ℝ => f i (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) 0) :
    R.testSlope μ Y (fun q => ∑ i ∈ S, f i q) =
      ∑ i ∈ S, R.testSlope μ Y (f i) := by
  unfold Restoration.testSlope
  rw [show (fun t : ℝ => ∑ i ∈ S, f i (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) =
    ∑ i ∈ S, (fun t : ℝ => f i (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) by
      funext t
      rw [Finset.sum_apply]]
  exact iteratedDeriv_sum hf

end RestoreBoundsAux

end SigmaModel
