module

public import SigmaModel.Proofs.Exp.WeightFactor.PrecisionInputs
public import SigmaModel.Proofs.Exp.WeightFactor.RegularChart

/-! # Regular nearby data instantiate the fixed-region chart (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Fixed inputs for the entire regional comparison. The strength ceiling and the scales
are determined before the distance between steps is chosen. -/
structure PairParameters (n : ℕ) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] where
  ref : StepOn ℝ n G G'
  region : Finset G'
  marks : Finset (Mark G G')
  Cl : StepClass
  valid : Cl.IsValid
  L : ℕ
  k : ℕ
  σ : ℕ → ℕ → ℝ
  U : ℝ
  W : ℝ
  Kc : ℝ
  P : ℝ
  H : ℝ
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  precK : ℝ
  precK_one : 1 ≤ precK

namespace PairParameters

variable (p : PairParameters n G G')

abbrev Reg (X : StepData) : Prop :=
  X.IsRegular p.Cl n p.L p.σ p.U p.W p.Kc p.P p.H p.k

@[expose] noncomputable def u : ℝ := stepU n p.L p.H p.P p.k
@[expose] noncomputable def w : ℝ := stepU n p.L p.H p.P (p.k-1)
@[expose] noncomputable def precisionMod : ℝ := 2*(4*√p.Cl.c₀+4*p.Cl.B)

/-- A pair has the common finite geometry and the two spectral domains, including the plane. -/
structure Data (p : PairParameters n G G') where
  X : StepOn ℝ n G G'
  Y : StepOn ℝ n G G'
  t : ℝ
  nonneg : 0 ≤ t
  small : 4*t ≤ 1
  geometry : RegionalAgreement X p.ref
  common : Common X Y
  regular : p.Reg X.toStepData
  regular' : p.Reg Y.toStepData
  near : X.toStepData.IsNear Y.toStepData p.rate p.σ t
  coarse : X.T.IsCoarse X.g X.T'
  coarse' : Y.T.IsCoarse Y.g Y.T'
  precision : IsWindowPrecision X.prec X.T.dist p.precK⁻¹ p.precK p.precK⁻¹ X.range
  precision' : IsWindowPrecision Y.prec Y.T.dist p.precK⁻¹ p.precK p.precK⁻¹ Y.range
  strength : 1 ≤ X.b
  positiveU : 0 < X.u
  ratioU : X.u ≤ X.u'
  smallU : 8*X.u' ≤ 1

theorem Data.geometry' (d : p.Data) : RegionalAgreement d.Y p.ref := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [d.common.same]; exact d.geometry.grid
  · rw [d.common.same]; exact d.geometry.fine
  · rw [d.common.same]; exact d.geometry.coarse
  · rw [d.common.same]; exact d.geometry.scale

/-- The fixed chart has uniform precision and covariance budgets. -/
structure Budget (p : PairParameters n G G') (K : ℝ) : Prop where
  one : 1 ≤ K
  root : p.Cl.B ≤ K
  block : (Fintype.card p.ref.g.block : ℝ) ≤ K
  strength : 2*stepH n p.L p.H p.k ≤ K
  covariance : p.precK ≤ K
  covarianceDiff : ((p.ref.free p.region p.marks).card:ℝ)^2*p.precK^2*p.precisionMod ≤ K

/-- These budgets depend on the fixed geometry and scales only. -/
theorem budget_exists : ∃ K, p.Budget K := by
  let K := 1+|p.Cl.B|+(Fintype.card p.ref.g.block : ℝ)+|2*stepH n p.L p.H p.k|+
    |p.precK|+|((p.ref.free p.region p.marks).card:ℝ)^2*p.precK^2*p.precisionMod|
  refine ⟨K,?_⟩
  have h₁ := le_abs_self p.Cl.B
  have h₂ := le_abs_self (2*stepH n p.L p.H p.k)
  have h₃ := le_abs_self p.precK
  have h₄ := le_abs_self (((p.ref.free p.region p.marks).card:ℝ)^2*p.precK^2*p.precisionMod)
  constructor <;> dsimp only [K] <;> linarith [abs_nonneg p.Cl.B,
    Nat.cast_nonneg (α := ℝ) (Fintype.card p.ref.g.block),abs_nonneg (2*stepH n p.L p.H p.k),
    abs_nonneg p.precK,
    abs_nonneg (((p.ref.free p.region p.marks).card:ℝ)^2*p.precK^2*p.precisionMod)]

/-- Instantiation on any fixed physical-spin chart with bounded rotation directions. -/
@[expose] noncomputable def Data.chart (d : p.Data) {K : ℝ} (hK : p.Budget K)
    {j : ℕ} (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice)
    (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) :
    RegularChart p.ref p.region p.marks j K p.w p.u p.Kc p.Cl.A := by
  have hGrid : d.X.g.IsRegular p.Cl.A := by
    obtain ⟨_,_,_,_,hO,_⟩ := d.regular.kernels
    exact hO.grid
  have hGrid' : d.Y.g.IsRegular p.Cl.A := by
    obtain ⟨_,_,_,_,hO,_⟩ := d.regular'.kernels
    exact hO.grid
  have hc₀ : d.X.S.c₀ = p.Cl.c₀ := by
    obtain ⟨_,_,_,hS,_,_⟩ := d.regular.kernels
    exact congrArg StepGeometry.c₀ hS
  have hd : d.X.S.dStar = p.Cl.d := by
    obtain ⟨_,_,_,hS,_,_⟩ := d.regular.kernels
    exact congrArg StepGeometry.dStar hS
  have hc₀pos : 0 ≤ p.Cl.c₀ := by linarith [p.valid.d_lt,p.valid.d_pos]
  have hprec : ∀ x y, |d.X.prec x y-d.Y.prec x y| ≤ p.precisionMod*(4*d.t) :=
    regular_precision_difference d.common p.valid p.rate_nonneg d.nonneg d.near
      d.regular d.regular'
  have hPM : 0 ≤ p.precisionMod := by
    have hB := p.valid.B_pos
    unfold precisionMod
    positivity
  have ht : 0 ≤ 4*d.t := mul_nonneg (by norm_num) d.nonneg
  have hcov := regional_covariance_bounds d.common d.geometry
    (B := p.region) (m := p.marks) (inv_pos.mpr (zero_lt_one.trans_le p.precK_one))
    (mul_nonneg hPM ht) d.precision d.precision' hprec
  refine {
    X := d.X
    Y := d.Y
    t := 4*d.t
    nonneg := ht
    geometry := d.geometry
    common := d.common
    kernels := ?_
    c₀Bound := ?_
    dBound := ?_
    uBound := ?_
    u'Bound := ?_
    strengthBound := ?_
    strengthPos := d.strength
    choice := choice
    V := V
    q := q
    A := A
    unit := hA
    regular := hGrid
    regular' := hGrid'
    coarse := d.coarse
    coarse' := d.coarse'
    tolerance := d.small
    scaleU := d.regular.scaleU.1
    scaleU' := d.regular.scaleU.2
    scaleK := d.regular.scaleK
    cov := ?_ }
  · exact regular_kernelComparison d.common p.valid p.rate_nonneg d.nonneg d.near d.regular
      d.regular' d.coarse d.coarse' hK.one hK.root (by rw [d.geometry.grid]; exact hK.block)
  · rw [hc₀]; exact ⟨hc₀pos,p.valid.c₀_lt.le⟩
  · rw [hd]; exact ⟨p.valid.d_pos.le,by linarith [p.valid.d_lt,p.valid.c₀_lt]⟩
  · exact ⟨d.positiveU.le,by linarith [d.ratioU,d.smallU]⟩
  · exact ⟨d.positiveU.le.trans d.ratioU,by linarith [d.smallU]⟩
  · rw [abs_of_nonneg (zero_le_one.trans d.strength)]
    exact d.regular.strength.2.trans hK.strength
  · intro x y
    have H := hcov x y
    simp only [inv_inv] at H
    refine ⟨H.1.trans hK.covariance,H.2.1.trans hK.covariance, H.2.2.trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK.covarianceDiff (by positivity)

end PairParameters
end SigmaModel.WeightFactor

