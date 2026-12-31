module

public import SigmaModel.Proofs.Lift.InverseVectorError.Spectral
public import SigmaModel.Proofs.Lift.InverseVectorError.Operators
public import SigmaModel.Statements.Lift.InverseError

/-!
# Input growth for LiftInverseVectorError
L3919–L3927, L3952–L3956 and L3981. The divergence source grows
polynomially and is small after removal of its constant on the outer box.
-/

@[expose] public section

open Filter Finset Set
open scoped Matrix Matrix.Norms.L2Operator
namespace SigmaModel.LiftInverseVectorError

open Bg Bg.Homotopy GaussianContext

noncomputable section

structure Parameters where
  c : ℝ
  C : ℝ
  B : ℝ
  D : ℕ
  d : ℕ
  A : ℕ
  a : ℕ
  v : ℝ
  M : ℝ
  hc : 0 < c
  hcC : c ≤ C
  hB : 0 < B
  K : ℝ
  δ : ℝ
  hK : 0 < K
  hδ : 0 < δ
  spec : ∀ {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℝ) (s : ℝ),
    MatrixInSpectralInterval c C H →
    let P := liftGaussianCov s C H
    P.PosDef ∧ ‖P‖ ≤ c⁻¹ ∧ ‖P⁻¹‖ ≤ C ∧ ‖H-P⁻¹‖ ≤ K * Real.exp (-δ*s^2)

structure Input (p : Parameters) where
  I : Type
  finite : Fintype I
  dec : DecidableEq I
  b : ℝ
  hb : Real.exp 1 < b
  H : Matrix I I ℝ
  linear : I → ℝ
  W : (I → ℝ) → ℝ
  F : (I → ℝ) → I → ℝ
  c₀ : ℝ
  data : letI := finite; letI := dec; LiftInverseData p.c p.C p.B b p.D p.d H linear W
  jets : letI := finite; ∀ i, HasPolynomialJets (fun z => F z i)
  bound : letI := finite; ∀ i r, r ≤ 4 → ∀ z,
    ‖iteratedFDeriv ℝ r (fun z' => F z' i) z‖ ≤ p.B * b ^ p.A * (1 + ‖z‖) ^ p.a
  constantBound : |c₀| ≤ p.B * b ^ p.A
  near : letI := finite; letI := dec; ∀ z, ‖z‖ ≤ Real.log b ^ p.v →
    |coordDiv (fun y i => (H *ᵥ y) i + linear i + coordDeriv i W y) F z - c₀| ≤
      b ^ (-p.M-1)

namespace Input

variable {p : Parameters}
local instance (x : Input p) : Fintype x.I := x.finite
local instance (x : Input p) : DecidableEq x.I := x.dec

def s (x : Input p) := Real.log x.b
def P (x : Input p) := liftGaussianCov x.s p.C x.H
def m (x : Input p) := liftGaussianMean x.P x.linear

theorem b_pos (x : Input p) : 0 < x.b := (Real.exp_pos _).trans x.hb
theorem s_one (x : Input p) : 1 ≤ x.s := by
  rw [s, ← Real.log_exp 1]
  exact Real.strictMonoOn_log (Real.exp_pos _) x.b_pos x.hb |>.le

theorem spectral (x : Input p) :
    x.P.PosDef ∧ ‖x.P‖ ≤ p.c⁻¹ ∧ ‖x.P⁻¹‖ ≤ p.C ∧
      ‖x.H-x.P⁻¹‖ ≤ p.K * Real.exp (-p.δ*x.s^2) :=
  p.spec x.H x.s x.data.1

abbrev context (p : Parameters) : GaussianContext where
  X := Input p
  I := Input.I
  finite := Input.finite
  dec := Input.dec
  s := Input.s
  P := Input.P
  m := Input.m
  C := p.c⁻¹
  B := p.B
  D := p.D
  hC := inv_pos.mpr p.hc
  hB := p.hB
  hs := s_one
  hP x := x.spectral.1
  hdiag x i := (le_abs_self _).trans ((entry_le_operatorNorm x.P i i).trans x.spectral.2.1)
  hcard x := x.data.2.1
  hm x := x.data.2.2.1

abbrev G (p : Parameters) := context p

def source (p : Parameters) : (G p).Vector := fun x => x.F

def weight (p : Parameters) : (G p).Vector := fun x z i => coordDeriv i x.W z

def offset (p : Parameters) : (G p).Vector :=
  fun x z i => ((x.H-x.P⁻¹) *ᵥ z) i

def score (p : Parameters) : (G p).Vector :=
  fun x z i => (x.H *ᵥ z) i + x.linear i + coordDeriv i x.W z

def constantSource (p : Parameters) : (G p).Scalar := fun x _ _ => x.c₀

def divergence (p : Parameters) : (G p).Scalar :=
  fun x z _ => coordDiv (score p x) x.F z

theorem source_growth (p : Parameters) : Growth (source p) p.A := by
  refine Growth.of_bound (fun x i => x.jets i) p.B 0 p.a
    (Filter.Eventually.of_forall fun x z i => ?_)
  have h := x.bound i 0 (by omega) z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  simpa [G, context, s, source, Real.exp_nat_mul, Real.exp_log x.b_pos] using h

theorem weight_growth (p : Parameters) : Growth (weight p) (-1) := by
  refine Growth.of_bound (fun x i => jets_coordDeriv x.data.2.2.2.1 i) p.B p.d 0
    (Filter.Eventually.of_forall fun x z i => ?_)
  have h := (x.data.2.2.2.2 i).2 0 (by omega) z (mem_univ _)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  simpa [G, context, s, weight, Real.exp_neg, Real.exp_log x.b_pos, mul_comm,
    mul_left_comm, mul_assoc] using h

theorem constant_growth (p : Parameters) : Growth (constantSource p) p.A := by
  refine Growth.of_bound (fun x _ => jets_const x.c₀) p.B 0 0
    (Filter.Eventually.of_forall fun x z j => ?_)
  simpa [G, context, s, constantSource, Real.exp_nat_mul, Real.exp_log x.b_pos] using
    x.constantBound

theorem coord_growth (p : Parameters) : Growth (G := G p) (L := (G p).I)
    (fun _ z i => z i) 0 := by
  refine Growth.of_bound (fun _ i => jets_proj i) 1 0 1
    (Filter.Eventually.of_forall fun x z i => ?_)
  simpa using (norm_le_pi_norm z i).trans (le_add_of_nonneg_left zero_le_one)

theorem offset_growth (p : Parameters) (q : ℝ) : Growth (offset p) q := by
  let g : (G p).Two := fun x _ ij => (x.H-x.P⁻¹) ij.2 ij.1
  have hg : Growth g q := by
    refine Growth.of_bound (fun x ij => jets_const ((x.H-x.P⁻¹) ij.2 ij.1)) p.K 0 0 ?_
    filter_upwards [(G p).eventually_scale_ge (max 1 (-q/p.δ))] with x hx z j
    have hs : -q/p.δ ≤ x.s := (le_max_right _ _).trans hx
    have ht : -p.δ*x.s^2 ≤ q*x.s := by
      have h := (div_le_iff₀ p.hδ).mp hs
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ x.s by linarith [x.s_one])]
    have hj := (entry_le_operatorNorm (x.H-x.P⁻¹) j.2 j.1).trans x.spectral.2.2.2
    simpa [g, G, context] using hj.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) p.hK.le)
  have h := (hg.mul ((coord_growth p).reindex fun _ ij => ij.1)).sum_coord
  rw [add_zero] at h
  convert h using 1
  funext x z j
  rfl

theorem score_offset (x : Input p) (z : x.I → ℝ) (i : x.I) :
    (x.H *ᵥ z) i + x.linear i - gaussianScore x.m x.P z i = offset p x z i := by
  have hdet := (Matrix.isUnit_iff_isUnit_det (A := x.P)).mp x.spectral.1.isUnit
  have hm : x.P⁻¹ *ᵥ x.m = -x.linear := by
    simp only [m, liftGaussianMean, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [gaussianScore, Matrix.mulVec_sub, Pi.sub_apply, hm, Pi.neg_apply]
  rw [offset, Matrix.sub_mulVec, Pi.sub_apply]
  ring

theorem gaussian_score_growth (p : Parameters) :
    Growth (G := G p) (L := (G p).I) (fun x z i => gaussianScore x.m x.P z i) 0 := by
  let g : (G p).Two := fun x _ ij => x.P⁻¹ ij.2 ij.1
  have hg : Growth g 0 := by
    refine Growth.of_bound (fun x ij => jets_const (x.P⁻¹ ij.2 ij.1)) p.C 0 0
      (Filter.Eventually.of_forall fun x z j => ?_)
    simpa [g] using (entry_le_operatorNorm x.P⁻¹ j.2 j.1).trans x.spectral.2.2.1
  have hm : Growth (G := G p) (L := (G p).I) (fun x _ i => x.m i) 0 := by
    refine Growth.of_bound (fun x i => jets_const (x.m i)) p.B 45 0
      (Filter.Eventually.of_forall fun x z i => ?_)
    simpa [G, context, s, Real.norm_eq_abs] using
      (norm_le_pi_norm x.m i).trans x.data.2.2.1
  have h := (hg.mul (((coord_growth p).add hm.neg).reindex fun _ ij => ij.1)).sum_coord
  simpa [g, gaussianScore, Matrix.mulVec, dotProduct, sub_eq_add_neg] using h

theorem score_growth (p : Parameters) : Growth (score p) 0 := by
  have h := ((gaussian_score_growth p).add (offset_growth p 0)).add
    ((weight_growth p).mono (by norm_num : (-1 : ℝ) ≤ 0))
  convert h using 1
  funext x z i
  dsimp [score, weight]
  rw [← score_offset]
  ring

private theorem coordDeriv_value_le {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (z : I → ℝ) (i : I) :
    |coordDeriv i f z| ≤ ‖iteratedFDeriv ℝ 1 f z‖ := by
  rw [coordDeriv, norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
  refine ((fderiv ℝ f z).le_opNorm (Pi.single i 1)).trans ?_
  have hi : ‖(Pi.single i 1 : I → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      by_cases h : j = i <;> simp [h]
  exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_eq (mul_one _)

theorem deriv_growth (p : Parameters) : Growth (G := G p) (L := (G p).I)
    (fun x z i => coordDeriv i (fun y => x.F y i) z) p.A := by
  refine Growth.of_bound (fun x i => jets_coordDeriv (x.jets i) i) p.B 0 p.a
    (Filter.Eventually.of_forall fun x z i => ?_)
  have h := (coordDeriv_value_le (fun y => x.F y i) z i).trans (x.bound i 1 (by omega) z)
  simpa [G, context, s, Real.exp_nat_mul, Real.exp_log x.b_pos] using h

theorem divergence_growth (p : Parameters) : Growth (divergence p) p.A := by
  have h := (score_growth p).vecScalar (source_growth p)
  have hd := ((deriv_growth p).reindex (Q := fun x => (G p).I x × Unit)
    fun _ ij => ij.1).sum_coord
  rw [zero_add] at h
  convert h.add hd.neg using 1
  funext x z j
  simp only [divergence, vecScalar, contract, coordDiv, sub_eq_add_neg, sum_add_distrib,
    sum_neg_distrib, source]

theorem divergence_centered_window (p : Parameters) :
    Window (fun x z j => divergence p x z j - constantSource p x z j) p.v (-p.M-1) := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro x z hz j
  have h := x.near z hz
  change _ ≤ Real.exp ((-p.M-1+ε)*x.s)
  refine h.trans ?_
  rw [Real.rpow_def_of_pos x.b_pos]
  apply Real.exp_le_exp.mpr
  change x.s * (-p.M-1) ≤ (-p.M-1+ε)*x.s
  rw [mul_comm x.s]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [x.s_one])

end Input
end
end SigmaModel.LiftInverseVectorError
