module

public import SigmaModel.Proofs.Exp.WeightFactor.FixedWalkReadout
public import SigmaModel.Proofs.Exp.WeightFactor.WindowScalar

/-! # Fixed scalar readout of the residual exponents (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory
open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

@[expose] noncomputable def readCV (X : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (S : Finset G) (v : ℝ) : Matrix S S ℝ :=
  fun x y => windowCov X.prec X.T.dist (X.free B m) X.range v x y

@[expose] noncomputable def readUV (X : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (S : Finset G) (v : ℝ) : Matrix S S ℝ :=
  fun x y => windowDefect X.prec X.T.dist (X.free B m) X.range v x y

/-- The spin independent residual is a scalar function of the two restricted windows. -/
@[expose] noncomputable def fixedScalar (X : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (S : Finset G) (x : S) : ℝ :=
  ((n:ℝ)-1)/2 *
    ((∑' k : ℕ, (-1:ℝ)^k / (k+1) * (readUV X B m S 0^(k+1)) x x) +
      ∑' k : ℕ, ∫ v in Set.Ioi (0:ℝ), (readCV X B m S v*(-readUV X B m S v)^(k+1)) x x)

omit [AddCommGroup G] in
theorem kerOne_matrix (S : Finset G) : (Matrix.of fun i j : S => kerOne (i : G) j) = 1 := by
  ext i j
  simp only [Matrix.of_apply, kerOne, Matrix.one_apply]
  split
  · rename_i h
    rw [ite_eq_left (Subtype.ext h)]
  · rename_i h
    rw [ite_eq_right (fun hij : i = j => h (congrArg Subtype.val hij))]

theorem fixedScalar_eq (X : StepOn ℝ n G G') (s : StepState n G G') (R : Finset G')
    (S : Finset G) (h : X.freeIn s R = S) (x : S) :
    residualScalar X s R ⟨x,h.symm ▸ x.property⟩ = fixedScalar X s.B s.m S x := by
  subst S
  unfold residualScalar fixedScalar
  simp only [walkDiag,dite_eq_left x.property,kerOne_matrix,one_mul]
  rfl

/-- Comparison of the scalar residual with uniform decay of the resolvent differences. -/
theorem fixedScalar_difference (X Y : StepOn ℝ n G G') (B : Finset G')
    (m : Finset (Mark G G')) (S : Finset G) (x : S)
    {D e : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e)
    (hC : ∀ v ≥ 0, ‖readCV Y B m S v‖ ≤ D/(1+v))
    (hU : ∀ v ≥ 0, ‖readUV X B m S v‖ ≤ 1/4/(1+v))
    (hV : ∀ v ≥ 0, ‖readUV Y B m S v‖ ≤ 1/4/(1+v))
    (hCD : ∀ v ≥ 0, ‖readCV X B m S v-readCV Y B m S v‖ ≤ e/(1+v))
    (hUV : ∀ v ≥ 0, ‖readUV X B m S v-readUV Y B m S v‖ ≤ e/(1+v))
    (hf : ∀ k : ℕ, IntegrableOn (fun v =>
      (readCV X B m S v*(-readUV X B m S v)^(k+1)) x x) (Set.Ioi 0))
    (hg : ∀ k : ℕ, IntegrableOn (fun v =>
      (readCV Y B m S v*(-readUV Y B m S v)^(k+1)) x x) (Set.Ioi 0))
    (hsf : Summable fun k : ℕ => ∫ v in Set.Ioi (0:ℝ),
      (readCV X B m S v*(-readUV X B m S v)^(k+1)) x x)
    (hsg : Summable fun k : ℕ => ∫ v in Set.Ioi (0:ℝ),
      (readCV Y B m S v*(-readUV Y B m S v)^(k+1)) x x) :
    |fixedScalar X B m S x-fixedScalar Y B m S x| ≤
      |((n:ℝ)-1)/2| * ((2+(D+1)*Real.pi)*e) := by
  have hu : ‖readUV X B m S 0‖ ≤ 1/4 := by simpa using hU 0 le_rfl
  have hv : ‖readUV Y B m S 0‖ ≤ 1/4 := by simpa using hV 0 le_rfl
  have hd : ‖readUV X B m S 0-readUV Y B m S 0‖ ≤ e := by simpa using hUV 0 le_rfl
  have H := scalar_log_difference (readUV X B m S 0) (readUV Y B m S 0) hu hv x
  have H' := scalar_integral_difference (readCV X B m S) (readCV Y B m S)
    (readUV X B m S) (readUV Y B m S) hD he hC hU hV hCD hUV x hf hg hsf hsg
  unfold fixedScalar
  rw [← mul_sub,abs_mul,show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)+(b-d) by intros; ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hL : _ ≤ 2*e := H.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  exact (abs_add_le _ _).trans ((add_le_add hL H').trans_eq (by ring))

/-- Transfer scalar convergence on the original restricted index set. -/
theorem scalarRead_integrable (X : StepOn ℝ n G G') (s : StepState n G G')
    (R : Finset G') (S : Finset G) (h : X.freeIn s R = S) (x : S)
    (hi : ∀ j : ℕ, IntegrableOn (fun v => walkDiag (X.freeIn s R)
      (windowCov X.prec X.T.dist (X.free s.B s.m) X.range v)
      (fun a b => -windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v a b)
      (j+1) x) (Set.Ioi (0:ℝ)))
    (hs : Summable fun j : ℕ => ∫ v in Set.Ioi (0:ℝ), |walkDiag (X.freeIn s R)
      (windowCov X.prec X.T.dist (X.free s.B s.m) X.range v)
      (fun a b => -windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v a b)
      (j+1) x|) :
    (∀ k : ℕ, IntegrableOn (fun v => (readCV X s.B s.m S v*
      (-readUV X s.B s.m S v)^(k+1)) x x) (Set.Ioi (0:ℝ))) ∧
    Summable (fun k : ℕ => ∫ v in Set.Ioi (0:ℝ),
      (readCV X s.B s.m S v*(-readUV X s.B s.m S v)^(k+1)) x x) := by
  subst S
  simp only [walkDiag,dite_eq_left x.property] at hi hs
  refine ⟨hi,?_⟩
  apply hs.of_norm_bounded
  intro k
  exact norm_integral_le_integral_norm _

end SigmaModel.WeightFactor
