module

public import SigmaModel.Proofs.Mob.RadialReduction.TestAlgebra
public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceTranslation
public import SigmaModel.Proofs.Spin.Contraction.LawRotation

/-!
# Initial factors for the reference polynomial
L5173–L5177 and L5188–L5192. The degree-one predictions can be used as
unit-bounded local tensor tests, with their scalar amplitudes as weights.
-/

public section

namespace SigmaModel.MobRadialReduction

open Bg
open scoped ENNReal NNReal

noncomputable section

/-- A normalized reference factor has unit norm and unit tangent derivative bound. -/
theorem reference_factor {n j r : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {K : ℕ}
    (hA : 0 < A) (T : SpinPredictionData n 1 g b 0)
    (hT : SpinPredictionTests C B j A K T) (hr : r ≤ j) (x : Lattice) :
    ∃ F : LocalTest (spinPredWindow g b 0 r x) n 1 1 1,
      ∀ q : Lattice → Amb n, F.test (fun y => q y.1) =
        A⁻¹ • T.test r x (fun y => q y.1) := by
  classical
  obtain ⟨halign,heq,hzero,hsm,hfac,hamp,hrem,hbound⟩ := hT r (by simpa using hr) x
  let f := T.test r x
  have hdec (y : spinPredWindow g b 0 r x) :
      spinDecay (euclNorm (y.1-ancestor g 0 x r)) ≤ 1 := by
    unfold spinDecay
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by
      have hh : 0 ≤ euclNorm (y.1-ancestor g 0 x r) := Real.sqrt_nonneg _
      linarith))
  have hder (q : Config (spinPredWindow g b 0 r x) n) y :
      spinSiteDeriv f q y ≤ ENNReal.ofReal A :=
    ((hbound q).2 y).1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hA.le (hdec y)))
  let F : LocalTest (spinPredWindow g b 0 r x) n 1 1 1 := by
    refine ⟨fun q => A⁻¹ • f q,?_,?_,?_,?_⟩
    · obtain ⟨W,hW,hC,hmem⟩ := hsm
      exact ⟨W,hW,hC.const_smul _,hmem⟩
    · intro g q
      change A⁻¹ • f (ambientConfig (rotConfig g q)) = tensorRot g (A⁻¹ • f (ambientConfig q))
      dsimp only [f]
      rw [heq.2 g q]
      exact (map_smul (SpinContraction.tensorRotationIsometry g) _ _).symm
    · intro q
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
      exact (mul_le_mul_of_nonneg_left (hbound q).1 (inv_nonneg.mpr hA.le)).trans_eq
        (inv_mul_cancel₀ hA.ne')
    · intro q y
      have hd := ((SpinGrouped.cOne_diff hsm q).hasFDerivAt.const_smul A⁻¹).fderiv
      unfold spinSiteDeriv
      refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
      change ‖(fderiv ℝ (A⁻¹ • T.test r x) (ambientConfig q)) (Pi.single y v)‖ ≤ 1
      rw [hd,smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hder q y)
      rw [ENNReal.toReal_ofReal hA.le] at hreal
      have hh := (SpinGrouped.site_value_le f q y v hv ht).trans hreal
      exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hA.le)).trans_eq (inv_mul_cancel₀ hA.ne')
  exact ⟨F,fun _ => rfl⟩

/-- The nonnegative microscopic amplitude weights are uniformly bounded after
normalization by the reference amplitude. -/
theorem reference_weight {n j r : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {K : ℕ}
    (_hA : 0 ≤ A) (T : SpinPredictionData n 1 g b 0)
    (hT : SpinPredictionTests C B j A K T) (hr : r ≤ j)
    (hb0 : 0 < B 0) (hbr : 0 < B r) (hlarge : A ≤ B r) (x : Lattice) :
    0 < T.amplitude r x / spinAmplitude n 1 (B 0) (B r) ∧
      T.amplitude r x / spinAmplitude n 1 (B 0) (B r) ≤ 2 := by
  have hp : 0 < T.amplitude r x := by
    unfold SpinPredictionData.amplitude
    apply Finset.prod_pos
    intro m hm
    have hm' := Finset.mem_range.mp hm
    exact ((hT m (by omega) x).2.2.2.2.1 (by omega)).1
  have hZ : 0 < spinAmplitude n 1 (B 0) (B r) := Real.rpow_pos_of_pos (div_pos hbr hb0) _
  have hh := (hT r (by omega) x).2.2.2.2.2.1
  simp only [Nat.zero_add] at hh
  have hratio : A / B r ≤ 1 := (div_le_iff₀ hbr).mpr (by simpa using hlarge)
  exact ⟨div_pos hp hZ,by linarith [(le_abs_self _).trans (hh.trans hratio)]⟩

end

end SigmaModel.MobRadialReduction
