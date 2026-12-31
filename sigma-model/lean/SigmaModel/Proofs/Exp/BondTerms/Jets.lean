module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Obs.Jets.Chart
import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet
import SigmaModel.Proofs.Bg.Gauss.Jets.Products

/-!
# Mixed jets for the unassigned energy (L1336, L1407–L1416)
For BondTermsSmall and TermsSmall, via the rotation pullback and the bilinear jet rule.
-/

public section

namespace SigmaModel.BondTerms

open ContinuousLinearMap ObsJets
open scoped Matrix

variable {E F H W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Bounds on all derivatives of the rotation pullback through order eight. -/
@[expose] def Jet8 (f : E → F) (a : ℝ) : Prop :=
  ContDiffAt ℝ (⊤ : ℕ∞) f 0 ∧ ∀ j ≤ 8, ‖iteratedFDeriv ℝ j f 0‖ ≤ a

theorem Jet8.mono {f : E → F} {a b : ℝ} (h : Jet8 f a) (hab : a ≤ b) :
    Jet8 f b := ⟨h.1, fun j hj => (h.2 j hj).trans hab⟩

theorem Jet8.const (a : F) : Jet8 (fun _ : E => a) ‖a‖ := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => simp [iteratedFDeriv_succ_const]

theorem Jet8.add {f g : E → F} {a b : ℝ} (hf : Jet8 f a) (hg : Jet8 g b) :
    Jet8 (fun z => f z + g z) (a + b) := by
  refine ⟨hf.1.add hg.1, fun j hj => ?_⟩
  rw [show (fun z => f z + g z) = f + g by rfl,
    iteratedFDeriv_add_apply (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))

theorem Jet8.smul {f : E → F} {a : ℝ} (hf : Jet8 f a) (c : ℝ) :
    Jet8 (fun z => c • f z) (|c| * a) := by
  refine ⟨hf.1.const_smul c, fun j hj => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (hf.1.of_le (by simp)), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 j hj) (abs_nonneg _)

theorem Jet8.sub {f g : E → F} {a b : ℝ} (hf : Jet8 f a) (hg : Jet8 g b) :
    Jet8 (fun z => f z - g z) (a + b) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem Jet8.sum {I : Type} (S : Finset I) {f : I → E → F} {a : I → ℝ}
    (hf : ∀ i ∈ S, Jet8 (f i) (a i)) :
    Jet8 (fun z => ∑ i ∈ S, f i z) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Jet8.const (E := E) (0 : F))
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i S)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem Jet8.bilinear (L : F →L[ℝ] H →L[ℝ] W) {f : E → F} {g : E → H} {a b : ℝ}
    (hf : Jet8 f a) (hg : Jet8 g b) :
    Jet8 (fun z => L (f z) (g z)) (4000000 * ‖L‖ * a * b) := by
  refine ⟨(L.contDiff.contDiffAt.comp 0 hf.1).clm_apply hg.1, fun j hj => ?_⟩
  have ha := (norm_nonneg _).trans (hf.2 0 (by omega))
  have hb := (norm_nonneg _).trans (hg.2 0 (by omega))
  have hf' := jet_le_of_derivatives 8 f 0 a hf.2
  have hg' := jet_le_of_derivatives 8 g 0 b hg.2
  have hfg := Bg.JetNormBilinear.proof L 8 f g 0 (hf.1.of_le (by simp)) (hg.1.of_le (by simp))
  refine (norm_iterated_le_jet hj (fun z => L (f z) (g z)) 0).trans ?_
  have hj' : (j.factorial : ℝ) ≤ 40320 := by
    have h := Nat.factorial_le hj
    norm_num at h
    exact_mod_cast h
  have h := mul_le_mul hf' hg' (Bg.JetNormNonneg.proof 8 g 0) (by positivity)
  refine (mul_le_mul_of_nonneg_left hfg (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ 40320 * (‖L‖ * ((9 * a) * (9 * b))) := by
      push_cast at h
      have hnon : 0 ≤ ‖L‖ * (Bg.jetNorm 8 f 0 * Bg.jetNorm 8 g 0) :=
        mul_nonneg (norm_nonneg L) (mul_nonneg (Bg.JetNormNonneg.proof 8 f 0)
          (Bg.JetNormNonneg.proof 8 g 0))
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg L) (mul_nonneg ha hb)]

theorem Jet8.inner {n : ℕ} {f g : E → Amb n} {a b : ℝ}
    (hf : Jet8 f a) (hg : Jet8 g b) :
    Jet8 (fun z => inner ℝ (f z) (g z)) (4000000 * a * b) := by
  apply (hf.bilinear (innerSL ℝ) hg).mono
  have ha := (norm_nonneg _).trans (hf.2 0 (by omega))
  have hb := (norm_nonneg _).trans (hg.2 0 (by omega))
  nlinarith [mul_le_mul_of_nonneg_right (norm_innerSL_le (𝕜 := ℝ) (E := Amb n))
    (mul_nonneg ha hb)]

theorem Jet8.readout {I : Type} {n : ℕ} {f : Config I n → F} {V : Config I n} {u a : ℝ}
    (hs : ∀ m (A : Fin m → I → Skew n),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => f (rotateSpins A z V)) 0)
    (hb : ∀ m ≤ 8, ∀ A : Fin m → I → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
        Jet8 (fun z => f (rotateSpins A z V)) a) : JetAt 8 u f V a := by
  refine ⟨fun m A => (hs m A).of_le (by simp), fun m hm A hA => ?_⟩
  have h := (hb m hm A hA).2 m hm
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h
  simp [Pi.norm_single]

section Rotation

variable {I : Type} {n m : ℕ} (A : Fin m → I → Skew n) (V : Config I n)

private theorem rotation_eq (x : I) {t : ℝ} (ht : t ≠ 0) (z : Fin m → ℝ) :
    (rotateSpins A z V x : Amb n) =
      rotated t (V x) (parameterGenerator (fun j => A j x) t⁻¹) z := by
  rw [rotateSpins_ambient, rotated, parameterGenerator_apply, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  field_simp

theorem rotation_smooth (x : I) : ContDiff ℝ (⊤ : ℕ∞)
    (fun z => (rotateSpins A z V x : Amb n)) := by
  simpa only [rotation_eq A V x (one_ne_zero : (1 : ℝ) ≠ 0)] using
    rotated_smooth 1 (V x) (parameterGenerator (fun j => A j x) (1 : ℝ)⁻¹)

private theorem parameter_norm (x : I) {u t : ℝ} (ht : 0 < t)
    (hmt : (m : ℝ) * u ≤ t) (hu : 0 ≤ u)
    (hA : ∀ j v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    ‖parameterGenerator (fun j => A j x) t⁻¹‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro z
  rw [parameterGenerator_apply, one_mul]
  have hm (j : Fin m) : ‖matrixEnd n (A j x)‖ ≤ u := by
    apply opNorm_le_bound _ hu
    intro v
    simpa only [matrixEnd_apply] using hA j v
  calc
    _ ≤ ∑ j, ‖(z j * t⁻¹) • matrixEnd n (A j x)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖z‖ * t⁻¹ * u := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, norm_mul, Real.norm_eq_abs t⁻¹, abs_of_pos (inv_pos.mpr ht)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_le_pi_norm z j)
        (inv_nonneg.mpr ht.le)) (hm j) (norm_nonneg _) (by positivity)
    _ = ‖z‖ * (((m : ℝ) * u) / t) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
      ring
    _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) ((div_le_one ht).mpr hmt)

theorem rotation_displacement (x : I) {u t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hmt : (m : ℝ) * u ≤ t) (hu : 0 ≤ u)
    (hA : ∀ j v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    Jet8 (fun z => (rotateSpins A z V x : Amb n) - V x) t := by
  let B := parameterGenerator (fun j => A j x) t⁻¹
  have h : Jet8 (displacement t (V x) B) 1 :=
    ⟨(displacement_smooth t (V x) B).contDiffAt, fun j _ =>
      norm_displacement_derivative ht ht' (V x) B (parameter_norm A x ht hmt hu hA) j⟩
  simpa [displacement, B, ← rotation_eq A V x ht.ne', smul_smul, mul_inv_cancel₀ ht.ne',
    abs_of_pos ht] using h.smul t

theorem rotation_near (x : I) (e : Amb n) {u t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hmt : (m : ℝ) * u ≤ t) (hu : 0 ≤ u)
    (hA : ∀ j v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    Jet8 (fun z => (rotateSpins A z V x : Amb n) - e) (t + ‖(V x : Amb n) - e‖) := by
  convert (rotation_displacement A V x ht ht' hmt hu hA).add
    (Jet8.const (E := Fin m → ℝ) ((V x : Amb n) - e)) using 1
  funext z
  abel

end Rotation

end SigmaModel.BondTerms
