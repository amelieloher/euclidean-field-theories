module

public import SigmaModel.Proofs.Lift.InverseVectorError.Data
public import SigmaModel.Proofs.Lift.VectorSeries.Identity
public import SigmaModel.Proofs.Lift.GaussianWindow.Proof

/-!
# LiftInverseVectorError
L3919–L3927 and L3939–L3981. Apply the vector series identity,
remove the constant divergence source, and bound each remaining term.
-/

public section

open Filter Finset
open scoped Matrix
namespace SigmaModel.LiftInverseVectorError

open Bg GaussianContext Input

noncomputable section

variable {p : Parameters}
local instance (x : Input p) : Fintype x.I := x.finite
local instance (x : Input p) : DecidableEq x.I := x.dec

def epsilon (p : Parameters) (F : (G p).Vector) : (G p).Vector :=
  fun x z j => -contract (offset p) (angle1 F) x z j -
    scalarVector (vecScalar (offset p) F) x z j

def remainder (p : Parameters) (J : ℕ) : (G p).Scalar :=
  fun x z j => ∑ h ∈ range J, ∑ k ∈ range (h+1),
    ((T0 (weight p))^[k] (vecScalar (weight p)
      (epsilon p ((T1 (weight p))^[h-k] (source p))))) x z j

private theorem epsilon_growth {F : (G p).Vector} {q : ℝ} (hF : Growth F q) (t : ℝ) :
    Growth (epsilon p F) (t+q) := by
  have ho := offset_growth p t
  convert (ho.contract hF.angle1).neg.add (ho.vecScalar hF).scalarVector.neg using 1
  funext x z j
  simp only [epsilon, sub_eq_add_neg]

private theorem iterate_epsilon_growth (p : Parameters) (h : ℕ) :
    Growth (epsilon p ((T1 (weight p))^[h] (source p))) (-p.M-1) := by
  have hi := (weight_growth p).iterate1 (source_growth p) h
  exact (epsilon_growth hi (-p.M-1-p.A)).mono (by linarith [Nat.cast_nonneg (α := ℝ) h])

private theorem remainder_growth (p : Parameters) (J : ℕ) :
    Growth (remainder p J) (-p.M-1) := by
  apply Growth.sum_finset
  intro h hh
  apply Growth.sum_finset
  intro k hk
  have he := iterate_epsilon_growth p (h-k)
  have hc := (weight_growth p).vecScalar he
  exact ((weight_growth p).iterate0 hc k).mono (by linarith [Nat.cast_nonneg (α := ℝ) k])

private theorem scalar_source_window (hwin : LiftGaussianWindow.Stmt)
    (p : Parameters) (J : ℕ) (u : ℝ) (hu : 45 < u) (huv : u < p.v) :
    Window (G := G p) (L := (G p).I)
      (fun x z j => ∑ h ∈ range (J+1),
        scalarVector ((T0 (weight p))^[h] (divergence p)) x z j) u (-p.M-1) := by
  apply Window.sum_finset
  intro h hh
  rw [← scalarVector_iterate_sub_const (divergence p) (fun x => x.c₀)
    (fun x => (divergence_growth p).jets x ()) h]
  have hs := (divergence_growth p).add (constant_growth p).neg
  exact Window.scalarVector_iterate hwin (weight_growth p)
    (by simpa only [sub_eq_add_neg, constantSource] using hs) h
    (divergence_centered_window p) hu huv

private theorem epsilon_apply (p : Parameters) (F : (G p).Vector)
    (x : Input p) (z : x.I → ℝ) (j : x.I) :
    epsilon p F x z j =
      -(∑ i, ((x.H *ᵥ z) i + x.linear i - gaussianScore x.m x.P z i) *
        gaussianG1 x.P x.m (F x) z i j) -
      gaussianG0 x.P x.m
        (fun y => ∑ i, ((x.H *ᵥ y) i + x.linear i - gaussianScore x.m x.P y i) *
          F x y i) z j := by
  simp only [epsilon, contract, angle1, scalarVector, angle0, vecScalar, ← score_offset]

private theorem series_formula (hseries : LiftVectorSeries.Stmt)
    (p : Parameters) (J : ℕ) (x : Input p) (z : x.I → ℝ) (j : x.I) :
    x.F z j - coordDivTwo (score p x) (liftInverseVector x.P x.m x.W x.F J) z j =
      ((T1 (weight p))^[J+1] (source p)) x z j +
      (∑ h ∈ range (J+1), scalarVector ((T0 (weight p))^[h] (divergence p)) x z j) -
      scalarVector ((T0 (weight p))^[J] (vecScalar (weight p) (source p))) x z j +
      (∑ h ∈ range (J+1), epsilon p ((T1 (weight p))^[h] (source p)) x z j) -
      scalarVector (remainder p J) x z j := by
  have hw (x : Input p) (z : x.I → ℝ) (i : x.I) :
      weight p x z i = coordDeriv i x.W z := rfl
  have h0 (f : (G p).Scalar) (h : ℕ) :=
    T0_iterate_apply (f := f) Input.W hw h x
  have h0' (f : (G p).Scalar) (h : ℕ) (y : x.I → ℝ) := congrFun (h0 f h) y
  have h1 (h : ℕ) := T1_iterate_apply (F := source p) Input.W hw h x
  have hs := (hseries x.P x.H x.m x.linear x.W x.F J x.spectral.1 x.data.1.1
    x.data.2.2.2.1 x.jets).2 z j
  -- The five terms here are the five terms of the fixed series statement.
  simp only [scalarVector, angle0, h0', h1, epsilon_apply, remainder, vecScalar, contract,
    weight, source, divergence, Pi.add_apply, liftInverseScalar, spinInverse] at hs ⊢
  exact hs

private theorem residual_window (hseries : LiftVectorSeries.Stmt)
    (hwin : LiftGaussianWindow.Stmt) (p : Parameters) (J : ℕ) (u : ℝ)
    (hu : 45 < u) (huv : u < p.v) (hJ : p.M + p.A ≤ J) :
    Window (G := G p) (L := (G p).I) (fun x z j =>
      x.F z j - coordDivTwo (score p x) (liftInverseVector x.P x.m x.W x.F J) z j)
      u (-p.M-1) := by
  have h1 := ((weight_growth p).iterate1 (source_growth p) (J+1)).mono
    (q := -p.M-1) (by push_cast; linarith)
  have h2 := scalar_source_window hwin p J u hu huv
  have h3 := (((weight_growth p).iterate0
    ((weight_growth p).vecScalar (source_growth p)) J).scalarVector).mono
    (q := -p.M-1) (by linarith)
  have h4 : Growth (G := G p) (L := (G p).I) (fun x z j =>
      ∑ h ∈ range (J+1), epsilon p ((T1 (weight p))^[h] (source p)) x z j) (-p.M-1) :=
    Growth.sum_finset _ _ (fun h _ => iterate_epsilon_growth p h)
  have h5 := (remainder_growth p J).scalarVector
  have h := ((((h1.window u).add h2).add (h3.window u).neg).add (h4.window u)).add
    (h5.window u).neg
  convert h using 1
  funext x z j
  rw [series_formula hseries]
  ring

end
end SigmaModel.LiftInverseVectorError

namespace SigmaModel

open LiftInverseVectorError GaussianContext

theorem LiftInverseVectorError.proof : LiftInverseVectorError.Stmt := by
  intro c C B D d A a u v M hc hcC hB hu huv hM
  obtain ⟨K, δ, hK, hδ, hspec⟩ := covariance_precision_bounds c C hc hcC
  let p : Parameters := ⟨c,C,B,D,d,A,a,v,M,hc,hcC,hB,K,δ,hK,hδ,hspec⟩
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (M + A)
  refine ⟨J₀, fun J hJ => ?_⟩
  have hJ' : p.M + p.A ≤ J := hJ₀.trans (Nat.cast_le.mpr hJ)
  have h := residual_window LiftVectorSeries.proof LiftGaussianWindow.proof p J u hu huv hJ'
  have he := Filter.eventually_comap.mp (h (1/2) (by norm_num))
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp he
  refine ⟨1, Real.exp (max 2 t), zero_lt_one,
    Real.exp_lt_exp.mpr (by linarith [le_max_left (2 : ℝ) t]), ?_⟩
  intro I _ _ b H linear W F c₀ hb hd hj hF hc₀ s P m score hnear z hz i
  have hb' : Real.exp 1 < b :=
    (Real.exp_lt_exp.mpr (by linarith [le_max_left (2 : ℝ) t])).trans_le hb
  let x : Input p := ⟨I, inferInstance, inferInstance, b, hb', H, linear, W, F, c₀,
    hd, hj, hF, hc₀, hnear⟩
  have ht' : t ≤ x.s := by
    have hp : 0 < b := (Real.exp_pos _).trans hb'
    have := Real.log_le_log (Real.exp_pos _) hb
    rw [Real.log_exp] at this
    exact (le_max_right _ _).trans this
  have hh := ht x.s ht' x rfl z hz i
  refine hh.trans ?_
  rw [one_mul, Real.rpow_def_of_pos x.b_pos]
  apply Real.exp_le_exp.mpr
  change (-M-1+1/2)*x.s ≤ x.s*(-M)
  rw [mul_comm x.s]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [x.s_one])

end SigmaModel
