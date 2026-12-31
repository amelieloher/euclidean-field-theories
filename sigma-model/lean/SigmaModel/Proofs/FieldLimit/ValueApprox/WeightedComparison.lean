module

public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Proofs.FieldLimit.ValueApprox.MomentTools

/-! # FieldValueApprox (L7947–L7952)

Apply the terminal cell bound to the signed finite weight sum.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueProof

theorem terminal_weighted {n L R k : ℕ} [NeZero L] [NeZero R]
    {β r B m p D : ℝ} (hp : 2 ≤ p) (hD : 0 ≤ D)
    (S : ℕ → ℝ) (ρ : ℝ → ℝ) (c : ℝ) (ζ h f : E2 → ℝ)
    (hmesh : (L : ℝ) ^ k / r = m⁻¹)
    (hw : (Function.support (fieldWeight m⁻¹ (fieldLocalize ζ h m f))).Finite)
    (a : ℝ) (ha : a = Real.sqrt (β / mobilityScale n β B) * mobAmplitude n β (S k))
    (hcell : ∀ z : Lattice,
      SpinLpLe (torusLaw β R R n) ⟨p, by linarith⟩
        (fun q => a • mobMean (mobAmplitude n β (S k))
          (square (fieldCorner R R (L ^ k) z) (L ^ k)) q -
          Real.sqrt (S k) • fieldDirection (L := L) ρ c S k z q) D) :
    eLpNorm (fun q => fieldLevelAverage L β r B S k (fieldLocalize ζ h m f) q -
      fieldSmooth (L := L) ρ c S k m ζ h f q) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (D * ∑' z, |fieldWeight m⁻¹ (fieldLocalize ζ h m f) z|) := by
  classical
  let pNN : ℝ≥0 := ⟨p, by linarith⟩
  have hpNN : 1 ≤ pNN := by exact_mod_cast (show 1 ≤ p by linarith)
  have hpcast : (pNN : ℝ≥0∞) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
  let s := hw.toFinset
  let u (z : Lattice) (q : Config (Site R R) n) :=
    mobMean (mobAmplitude n β (S k)) (square (fieldCorner R R (L ^ k) z) (L ^ k)) q
  let v (z : Lattice) (q : Config (Site R R) n) := fieldDirection (L := L) ρ c S k z q
  have hsum (F : Lattice → Amb n) : (∑' z, w z • F z) = ∑ z ∈ s, w z • F z := by
    apply tsum_eq_sum
    intro z hz
    have he : w z = 0 := by simpa [s, w, Function.mem_support] using hz
    simp [he]
  have hmoment := finite_weighted_moment hpNN w hw
    (fun z q => a • u z q - Real.sqrt (S k) • v z q) hD hcell
  have he (q : Config (Site R R) n) :
      fieldLevelAverage L β r B S k (fieldLocalize ζ h m f) q -
        fieldSmooth (L := L) ρ c S k m ζ h f q =
          ∑' z, w z • (a • u z q - Real.sqrt (S k) • v z q) := by
    unfold fieldLevelAverage fieldSmooth fieldSmoothAmbient
    rw [← ha, hmesh]
    change a • (∑' z, w z • u z q) - Real.sqrt (S k) • (∑' z, w z • v z q) = _
    rw [hsum, hsum, hsum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_sub, smul_comm a (w z), smul_comm (Real.sqrt (S k)) (w z)]
  simp_rw [he]
  rw [← hpcast]
  exact hmoment.2

end SigmaModel.FieldValueProof
