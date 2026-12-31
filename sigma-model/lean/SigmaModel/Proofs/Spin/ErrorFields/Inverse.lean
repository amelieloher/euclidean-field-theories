module

public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Envelope
public import SigmaModel.Defs.Spin.Inverse
public import SigmaModel.Proofs.Bg.Gauss2.Inverse.NeumannEnvelope

/-!
# Finite inverse estimates (L3574–L3591)

The projected leading field uses an affine derivative envelope. The rest of
the finite series is small using the uniform score bound.
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open Bg MeasureTheory
open scoped Matrix

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

/-- The leading inverse commutes with a finite linear combination of bounded sources. -/
theorem gaussianG0_sum (P : Matrix I I ℝ) (m : I → ℝ)
    (f : A → (I → ℝ) → ℝ) (hf : ∀ a, Measurable (f a))
    (B : ℝ) (hb : ∀ a z, |f a z| ≤ B) (c : A → ℝ) (z : I → ℝ) (i : I) :
    gaussianG0 P m (fun z => ∑ a, c a * f a z) z i =
      ∑ a, c a * gaussianG0 P m (f a) z i := by
  let ν := gaussianCoords (0 : I → ℝ) P
  let J := Set.Ioc (0 : ℝ) (Real.pi / 2)
  have hi (a : A) (t : ℝ) :
      Integrable (fun w => w i * (c a * f a (gaussianAngle m z w t))) ν := by
    have hw : Integrable (fun w : I → ℝ => |w i|) ν :=
      ((GaussianInverse.coord_memLp P i 1 (by simp)).integrable le_rfl).norm
    refine (hw.const_mul (|c a| * B)).mono' ?_ (ae_of_all _ fun w => ?_)
    · exact ((measurable_pi_apply i).mul (measurable_const.mul
        ((hf a).comp (by unfold gaussianAngle; fun_prop)))).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ |w i| * (|c a| * B) := by gcongr; exact hb a _
        _ = _ := by ring
  have houter (a : A) : Integrable
      (fun t => ∫ w, w i * (c a * f a (gaussianAngle m z w t)) ∂ν) (volume.restrict J) := by
    have hm : Measurable (fun p : ℝ × (I → ℝ) =>
        p.2 i * (c a * f a (gaussianAngle m z p.2 p.1))) := by
      unfold gaussianAngle
      fun_prop
    have hm' := hm.stronglyMeasurable.integral_prod_right' (ν := ν)
    have hw : Integrable (fun w : I → ℝ => |w i|) ν :=
      ((GaussianInverse.coord_memLp P i 1 (by simp)).integrable le_rfl).norm
    refine (integrable_const ((|c a| * B) * ∫ w, |w i| ∂ν)).mono'
      hm'.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    calc
      _ ≤ ∫ w, (|c a| * B) * |w i| ∂ν := by
        refine norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ fun w => ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ |w i| * (|c a| * B) := by gcongr; exact hb a _
          _ = _ := by ring
      _ = _ := integral_const_mul _ _
  unfold gaussianG0
  simp only [Finset.mul_sum]
  have he (t : ℝ) : (∫ w, ∑ a, w i * (c a * f a (gaussianAngle m z w t)) ∂ν) =
      ∑ a, ∫ w, w i * (c a * f a (gaussianAngle m z w t)) ∂ν :=
    integral_finsetSum _ (fun a _ => hi a t)
  change (∫ t in J, ∫ w, ∑ a, w i * (c a * f a (gaussianAngle m z w t)) ∂ν) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => houter a)]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [mul_left_comm (b := c a), integral_const_mul]
  rfl

private theorem geometric_le {K : ℝ} (hK : 0 ≤ K) (hK₁ : K ≤ 1/2) (J : ℕ) :
    ∑ h ∈ Finset.range J, K ^ (h+1) ≤ 2*K := by
  have hgeom (j : ℕ) : ∑ h ∈ Finset.range j, K ^ (h+1) ≤ 2*K*(1-K^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith only [ih, mul_nonneg (pow_nonneg hK j)
        (mul_nonneg hK (show 0 ≤ 1-2*K by linarith))]
  exact (hgeom J).trans (by nlinarith [mul_nonneg hK (pow_nonneg hK J)])

/-- A uniform small derivative envelope for the corrections after the leading inverse. -/
theorem inverse_remainder_le (P : Matrix I I ℝ) (m : I → ℝ)
    (W f : (I → ℝ) → ℝ) (hP : P.PosDef) (hW : ContDiff ℝ 2 W)
    (hf : ContDiff ℝ 1 f) (s : I → ℝ) (H : Matrix I I ℝ)
    (B D K : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K) (hK₁ : K ≤ 1/2)
    (hs : ∀ z i, |coordDeriv i W z| ≤ s i)
    (hH : ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ H i j)
    (hb : ∀ z i, |coordDeriv i f z| ≤ B)
    (hp : ∀ i, ∑ j, |P i j| ≤ D)
    (hn : ∀ i, ∑ j, |spinInverseEnvelope P s H i j| ≤ K)
    (J : ℕ) (z : I → ℝ) (i : I) :
    |spinInverse P m W f J z i - gaussianG0 P m f z i| ≤ D * B * (2*K) := by
  let N := spinInverseEnvelope P s H
  let a : I → ℝ := fun _ => B
  have hpow (h : ℕ) (j : I) : |((N^h) *ᵥ a) j| ≤ K^h*B := by
    induction h generalizing j with
    | zero => simp [a, abs_of_nonneg hB]
    | succ h ih =>
      rw [pow_succ' N, ← Matrix.mulVec_mulVec]
      calc
        _ ≤ ∑ k, |N j k| * |((N^h) *ᵥ a) k| := by
          simpa [Matrix.mulVec, dotProduct, abs_mul] using
            Finset.abs_sum_le_sum_abs (fun k => N j k * ((N^h) *ᵥ a) k) Finset.univ
        _ ≤ ∑ k, |N j k| * (K^h*B) := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (ih k) (abs_nonneg _)
        _ = (∑ k, |N j k|) * (K^h*B) := by rw [Finset.sum_mul]
        _ ≤ K^(h+1)*B := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_right (hn j) (by positivity)
  have hh := GaussianNeumannEnvelope.proof P m W f a s H hP hW hf hs hH hb
  have hterm (h : ℕ) : |gaussianG0 P m ((spinInverseStep P m W)^[h] f) z i| ≤
      D*(K^h*B) := by
    refine ((hh h).2.2 z i).trans ?_
    calc
      _ ≤ ∑ j, |P i j| * (K^h*B) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpow h j)) (abs_nonneg _)
      _ = (∑ j, |P i j|) * (K^h*B) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp i) (by positivity)
  unfold spinInverse
  rw [Finset.sum_range_succ', Function.iterate_zero_apply, add_sub_cancel_right]
  calc
    _ ≤ ∑ h ∈ Finset.range J, |gaussianG0 P m ((spinInverseStep P m W)^[h+1] f) z i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Finset.range J, D * (K^(h+1)*B) := Finset.sum_le_sum fun h _ => hterm _
    _ = D*B*(∑ h ∈ Finset.range J, K^(h+1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geometric_le hK hK₁ J) (mul_nonneg hD hB)

/-- Factorized affine derivative budget for the leading term. -/
theorem leading_envelope (P : Matrix I I ℝ) (m : I → ℝ)
    (f : (I → ℝ) → ℝ) (a b : I → ℝ) (d : ℝ)
    (hP : P.PosDef) (hf : ContDiff ℝ 1 f)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hd : 0 ≤ d)
    (h : ∀ z i, |coordDeriv i f z| ≤ a i * (d + ∑ j, b j * |z j|))
    (z : I → ℝ) (i : I) :
    |gaussianG0 P m f z i| ≤ (∑ j, |P i j| * a j) *
      (d + ∑ j, b j * (|m j| + |z j - m j| + Real.sqrt (P j j))) := by
  have h' := GaussianInverseEnvelope.proof P m f (fun i => a i * d)
    (fun i j => a i * b j) hP hf (fun i => mul_nonneg (ha i) hd)
    (fun i j => mul_nonneg (ha i) (hb j)) (fun z i => by
      simpa only [mul_add, Finset.mul_sum, mul_assoc] using h z i) z i
  refine h'.trans_eq ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_add]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The scalar projection of the full inverse is bounded by the projected
leading envelope and the sum of the coordinate correction bounds. -/
theorem projected_inverse_le (P : Matrix I I ℝ) (m : I → ℝ)
    (W : (I → ℝ) → ℝ) (f : A → (I → ℝ) → ℝ) (c : A → ℝ)
    (hP : P.PosDef) (hW : ContDiff ℝ 2 W) (hf : ∀ j, ContDiff ℝ 1 (f j))
    (B₀ B D K : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K) (hK₁ : K ≤ 1/2)
    (s : I → ℝ) (H : Matrix I I ℝ)
    (hs : ∀ z i, |coordDeriv i W z| ≤ s i)
    (hH : ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ H i j)
    (hb : ∀ a z i, |coordDeriv i (f a) z| ≤ B)
    (hbounded : ∀ a z, |f a z| ≤ B₀)
    (hc : ∀ a, |c a| ≤ 1)
    (hp : ∀ i, ∑ j, |P i j| ≤ D)
    (hn : ∀ i, ∑ j, |spinInverseEnvelope P s H i j| ≤ K)
    (a b : I → ℝ) (d : ℝ) (ha : ∀ i, 0 ≤ a i) (hb' : ∀ i, 0 ≤ b i) (hd : 0 ≤ d)
    (h : ∀ z i, |coordDeriv i (fun z => ∑ j, c j * f j z) z| ≤
      a i * (d + ∑ j, b j * |z j|))
    (J : ℕ) (z : I → ℝ) (i : I) :
    |∑ j, c j * spinInverse P m W (f j) J z i| ≤
      (∑ j, |P i j| * a j) *
        (d + ∑ j, b j * (|m j| + |z j - m j| + Real.sqrt (P j j))) +
        Fintype.card A * (D*B*(2*K)) := by
  let G := fun j => gaussianG0 P m (f j) z i
  let U := fun j => spinInverse P m W (f j) J z i
  have he : (∑ j, c j * U j) = (∑ j, c j * G j) + ∑ j, c j * (U j-G j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hproj : ContDiff ℝ 1 (fun z => ∑ j, c j * f j z) :=
    ContDiff.sum fun j _ => contDiff_const.mul (hf j)
  change |∑ j, c j * U j| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [show (∑ j, c j * G j) = gaussianG0 P m (fun z => ∑ j, c j * f j z) z i from
      (gaussianG0_sum P m f (fun j => (hf j).continuous.measurable) B₀ hbounded c z i).symm]
    exact leading_envelope P m _ a b d hP hproj ha hb' hd h z i
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : A, D*B*(2*K) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_mul (hc j) (inverse_remainder_le P m W (f j) hP hW (hf j)
          s H B D K hB hD hK hK₁ hs hH (hb j) hp hn J z i)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp

/-- Uniform first and second derivative estimates on the potential bound the
unweighted correction matrix by a factor proportional to the coordinate count. -/
theorem correction_row_bound (P : Matrix I I ℝ) (S B : ℝ)
    (hS : 0 ≤ S) (_hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, |P i j| ≤ B) (hdiag : ∀ i, Real.sqrt (P i i) ≤ B) (i : I) :
    ∑ j, |spinInverseEnvelope P (fun _ => S) (fun _ _ => S) i j| ≤
      2 * Fintype.card I * S * B := by
  classical
  unfold spinInverseEnvelope
  have hpos (j : I) : 0 ≤ (∑ k, S*|P k j|) +
      if i = j then ∑ k, S * Real.sqrt (P k k) else 0 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by split <;> positivity)
  simp_rw [abs_of_nonneg (hpos _)]
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  have h₁ : ∑ k : I, ∑ j : I, S*|P k j| ≤ ∑ _ : I, S*B := by
    apply Finset.sum_le_sum
    intro k _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow k) hS
  have h₂ : ∑ k : I, S * Real.sqrt (P k k) ≤ ∑ _ : I, S*B :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hdiag k) hS
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at *
  linarith

end SigmaModel.SpinErrorFieldsBounds
