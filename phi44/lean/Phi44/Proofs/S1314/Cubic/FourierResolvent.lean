module

public import Phi44.Proofs.S1314.Cubic.TensorFourier
public import Phi44.Proofs.S1314.Cubic.ReferenceKernel
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.S7.RefPlaneWave

/-!
# Fourier multiplier of the cubic resolvent

Symmetry of the precision moves it onto the Fourier character. The
translation invariance of the solution confines the transform to
the momentum triples whose sum is zero.
-/

open Matrix Complex Finset
open scoped Matrix ComplexConjugate Kronecker

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

public theorem cubic_tensorTransform_mulVec {M : Matrix (TorusSite N × TorusSite N × TorusSite N)
    (TorusSite N × TorusSite N × TorusSite N) ℝ}
    (hM : M.IsSymm) (f : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (p : TorusSite N × TorusSite N × TorusSite N) {s : ℝ}
    (he : ∀ x, ∑ y, (M x y : ℂ) * cubicTensorWave p y = (s : ℂ) * cubicTensorWave p x) :
    cubicTensorTransform (fun x => ((M *ᵥ f) x : ℂ)) p =
      (s : ℂ) * cubicTensorTransform (fun x => (f x : ℂ)) p := by
  let c (x : TorusSite N × TorusSite N × TorusSite N) := conj (cubicTensorWave p x)
  have hec (x : TorusSite N × TorusSite N × TorusSite N) :
      (∑ y, (M x y : ℂ) * c y) = (s : ℂ) * c x := by
    simpa only [map_sum, map_mul, conj_ofReal, c] using congrArg (conj : ℂ → ℂ) (he x)
  unfold cubicTensorTransform
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ y, (f y : ℂ) * ∑ x, (M y x : ℂ) * c x := by
      refine sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x _ => by
        rw [hM.apply x y]
        dsimp only [c]
        ring
    _ = _ := by
      simp only [hec, c, Finset.mul_sum]
      exact sum_congr rfl fun y _ => by ring

/-- Each reference kernel coefficient in Fourier space is the
corresponding source coefficient divided by the shifted sum of
the three precision eigenvalues. -/
public theorem cubic_referenceKernel_fourier (ha : GaussianReference.alias.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ)
    {ν t u : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hu : 0 < u)
    (hC : (refCov b m N ν t).PosDef) (p : TorusSite N × TorusSite N × TorusSite N) :
    let S (x : TorusSite N) := (cubicReferenceSymbol (b := b) m ν t x)⁻¹
    cubicTensorTransform (fun x => (cubicReferenceKernel b m N ν t u x : ℂ)) p =
      cubicTensorTransform (fun x => (cubicReferenceSource b m N ν t x : ℂ)) p /
        ((u + S p.1 + S p.2.1 + S p.2.2 : ℝ) : ℂ) := by
  intro S
  let C := refCov b m N ν t
  let A := C⁻¹
  let M := cubicTensorMatrix A u
  let f := cubicReferenceKernel b m N ν t u
  let Z := cubicReferenceSource b m N ν t
  have hA := (posDef_inv_iff.mpr hC).posSemidef
  have hM : M.IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (cubic_tensorMatrix_posDef hA hu).isHermitian.eq
  have hCUnit : IsUnit C.det := (isUnit_iff_isUnit_det _).mp hC.isUnit
  have hS (x : TorusSite N) : 0 < cubicReferenceSymbol (b := b) m ν t x := by
    have hω : 0 ≤ omegaSymbol (torusMomentum x) :=
      sum_nonneg fun k _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
    exact (div_pos (by norm_num : (0 : ℝ) < 1 / 3072) (add_pos_of_nonneg_of_pos hω ht.1)).trans_le
      (refCov_symbol_bounds (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave)
        torusFourier hb hodd m hν ht x).1
  have he (j x : TorusSite N) : ∑ y, (A x y : ℂ) * formWave j y = (S j : ℂ) * formWave j x :=
    inv_formWave C hCUnit (formWave j) _ (hS j).ne' (ha b hb hodd N hN m ν hν t ht.1 j) x
  have hz : M *ᵥ f = Z := cubic_tensor_resolvent_mulVec hA hu Z
  have hMwave (x : TorusSite N × TorusSite N × TorusSite N) :
      (∑ y, (M x y : ℂ) * cubicTensorWave p y) =
        ((u + S p.1 + S p.2.1 + S p.2.2 : ℝ) : ℂ) * cubicTensorWave p x := by
    simpa only [Complex.ofReal_add] using cubic_tensorMatrix_wave A u (fun j => (S j : ℂ)) he p x
  have hh := cubic_tensorTransform_mulVec hM f p hMwave
  rw [hz] at hh
  have hs : ∀ j, 0 ≤ S j := fun j => inv_nonneg.mpr (hS j).le
  have hpos : 0 < u + S p.1 + S p.2.1 + S p.2.2 := by linarith only [hu, hs p.1, hs p.2.1, hs p.2.2]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hpos.ne')).mpr (by rw [mul_comm]; exact hh.symm)

private theorem cubic_wave_add_first (p q x : TorusSite N) :
    formWave (p + q) x = formWave p x * formWave q x := by
  simp only [formWave_char, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]

private theorem cubic_wave_translate_sum (p x : TorusSite N × TorusSite N × TorusSite N) (a : TorusSite N) :
    cubicTensorWave p (x.1 + a, x.2.1 + a, x.2.2 + a) =
      cubicTensorWave p x * formWave (p.1 + p.2.1 + p.2.2) a := by
  simp only [cubicTensorWave, cubic_formWave_add, cubic_wave_add_first]
  ring

private theorem cubic_wave_sum_nonzero (p : TorusSite N) (hp : p ≠ 0) : ∑ a, formWave p a = 0 := by
  have hzero (a : TorusSite N) : exp (-(wavePhase (0 : TorusSite N) a * I)) = 1 := by simp [wavePhase]
  simpa only [hzero, mul_one, hp, ite_false, formWave] using (torusFourier N).1 p 0

/-- A common translation-invariant three-index function has Fourier
support on the zero-total-momentum triples. -/
public theorem cubic_tensorTransform_zero_off_sector
    (f : TorusSite N × TorusSite N × TorusSite N → ℂ)
    (hf : ∀ i j k a, f (i + a, j + a, k + a) = f (i, j, k))
    (p : TorusSite N × TorusSite N × TorusSite N) (hp : p.1 + p.2.1 + p.2.2 ≠ 0) :
    cubicTensorTransform f p = 0 := by
  let S := p.1 + p.2.1 + p.2.2
  let T := cubicTensorTransform f p
  have he (a : TorusSite N) : T = T * conj (formWave S a) := by
    let e : Equiv.Perm (TorusSite N) := Equiv.addRight a
    let E := e.prodCongr (e.prodCongr e)
    calc
      _ = ∑ x, f (E x) * conj (cubicTensorWave p (E x)) :=
        (Equiv.sum_comp E (fun x => f x * conj (cubicTensorWave p x))).symm
      _ = _ := by
        unfold T cubicTensorTransform
        rw [Finset.sum_mul]
        refine sum_congr rfl fun x _ => ?_
        change f (x.1 + a, x.2.1 + a, x.2.2 + a) *
            conj (cubicTensorWave p (x.1 + a, x.2.1 + a, x.2.2 + a)) = _
        rw [hf, cubic_wave_translate_sum, map_mul, mul_assoc]
  have h := sum_congr (s₁ := (univ : Finset (TorusSite N))) rfl (fun a _ => he a)
  have hw : (∑ a, conj (formWave S a)) = 0 := by rw [← map_sum, cubic_wave_sum_nonzero S hp, map_zero]
  rw [sum_const, ← mul_sum, hw, mul_zero] at h
  have hcard : Fintype.card (TorusSite N) = N ^ 4 := by simp [TorusSite]
  simp only [card_univ, hcard, nsmul_eq_mul, Nat.cast_pow] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N)))

end Phi44.Proofs
