module

public import SigmaModel.Statements.Stiff.GaussianParts
import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Law
import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Expansion
import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Cumulants
import SigmaModel.Proofs.Euclid.Cumulants.LogCumulants
import SigmaModel.Proofs.Euclid.Gibbs.Normalize
import SigmaModel.Proofs.Euclid.Gibbs.IBP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# `GaussianFreeEnergy` (P2:L2714–2735)

The derivatives at parameter zero of the free energy at strength one.

`EuclidLogCumulants` writes the derivative as a sum over partitions of cumulants of the
derivatives of the potential. A block is `c + t q + t² r + e`, with a constant `c` from the
parameter quadratic, polynomials `q`, `r` and an error `e` of order `t³`. Partitions into three
or more blocks are of order `t³`; those into two blocks are the covariances which occur in the
derivative of the Gaussian variance. The law of the potential is compared with the Gaussian by
integration by parts (`Setting.first_order`, `Setting.second_order`), so `GaussianMoments` is
not used.
-/

open Finset MvPolynomial MeasureTheory SigmaModel.Stiff SigmaModel.Compact SigmaModel.Pred Matrix
open scoped ENNReal NNReal ContDiff

namespace SigmaModel.GaussianFreeEnergy

/-- The sum of the factorials which bounds the cumulants of the partitions of `Fin m`. -/
private noncomputable def countN (m : ℕ) : ℝ :=
  ∑ π : Finpartition (univ : Finset (Fin m)),
    ∑ P : Finpartition (univ : Finset π.parts), ((P.parts.card - 1).factorial : ℝ)

private noncomputable def constCov (Λ : ℝ) : ℝ :=
  let L := max Λ 1
  let α := constA Λ 8
  let M4 := Λ * L ^ 4
  let M6 := Λ * (L ^ 6 + 1)
  4 * M4 * M6 + 2 * M6 ^ 2 + Λ ^ 2 * α + Λ * α * M4 + (M4 + Λ * α) * (Λ * α)

private noncomputable def constBig (Λ : ℝ) : ℝ :=
  max (Λ * max Λ 1 ^ 4 + Λ * max Λ 1 ^ 6 + Λ) 1

private noncomputable def constC (Λ : ℝ) : ℝ :=
  Λ * constB Λ 4 + Λ * constA Λ 8 + Λ + 32 * constCov Λ +
    (∑ m ∈ range 7, countN m) * constBig Λ ^ 6 + 1

private theorem countN_nonneg (m : ℕ) : 0 ≤ countN m :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem constCov_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 ≤ constCov Λ := by
  have hL : (0 : ℝ) ≤ max Λ 1 := zero_le_one.trans (le_max_right _ _)
  have hα := constA_nonneg hΛ 8
  unfold constCov
  positivity

private theorem constC_pos {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 < constC Λ := by
  have hα := constA_nonneg hΛ 8
  have hβ := constB_nonneg hΛ 4
  have hK := constCov_nonneg hΛ
  have hN : 0 ≤ ∑ m ∈ range 7, countN m := sum_nonneg fun m _ => countN_nonneg m
  have hB : 0 ≤ constBig Λ := zero_le_one.trans (le_max_right _ _)
  unfold constC
  positivity

private theorem final_bound {Λ t X1 X2 X3 X4 X5 : ℝ} (ht : 0 ≤ t)
    (h1 : |X1| ≤ Λ * (constB Λ 4 * t ^ 2)) (h2 : |X2| ≤ Λ * (constA Λ 8 * t))
    (h3 : |X3| ≤ Λ * t ^ 3) (h4 : |X4| ≤ 64 * (constCov Λ * t ^ 3))
    (h5 : |X5| ≤ (∑ m ∈ range 7, countN m) * constBig Λ ^ 6 * t ^ 3) :
    |t * X1 + t ^ 2 * X2 + X3 - X4 / 2 + X5| ≤ constC Λ * t ^ 3 := by
  have a1 : |t * X1| ≤ Λ * constB Λ 4 * t ^ 3 := by
    rw [abs_mul, abs_of_nonneg ht]
    refine (mul_le_mul_of_nonneg_left h1 ht).trans_eq ?_
    ring
  have a2 : |t ^ 2 * X2| ≤ Λ * constA Λ 8 * t ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg t)).trans_eq ?_
    ring
  have a4 : |X4 / 2| ≤ 32 * constCov Λ * t ^ 3 := by
    rw [abs_div, abs_two]
    linarith
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have h := (abs_add_le (t * X1 + t ^ 2 * X2 + X3 - X4 / 2) X5).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) h3)) a4)) h5)
  refine h.trans ?_
  unfold constC
  linarith

/-- The data of the statement. -/
private structure Data (d : ℕ) (Λ : ℝ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] where
  U : Set (κ → ℝ)
  W : (κ → ℝ) → EuclidCoords ι d → ℝ
  γ : ℝ
  A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ
  S : Matrix κ κ ℝ
  P₂ : MvPolynomial (κ ⊕ EuclidCoord ι d) ℝ
  P₄ : MvPolynomial (κ ⊕ EuclidCoord ι d) ℝ
  t : ℝ
  fam : EuclidFamily U W γ
  mem0 : 0 ∈ U
  pos : A.PosDef
  row : ∀ i, ∑ j, |A⁻¹ i j| ≤ Λ
  t0 : 0 ≤ t
  t1 : t ≤ 1
  deg₂ : P₂.totalDegree ≤ 4
  deg₄ : P₄.totalDegree ≤ 6
  err : (κ → ℝ) → EuclidCoords ι d → ℝ
  err_eq : ∀ θ y, err θ y = W θ y - ((∑ a, ∑ c, y a * A a c * y c) / 2 +
    (∑ k, ∑ l, θ k * S k l * θ l) / 2 +
    t * eval (Sum.elim θ y) P₂ + t ^ 2 * eval (Sum.elim θ y) P₄)
  mom : ∀ c, MemLp (fun y => y c) ((72 : ℝ≥0) : ℝ≥0∞) (euclidLaw 1 (W 0)) ∧
    euclidLp (euclidLaw 1 (W 0)) 72 (fun y => y c) ≤ Λ
  jet : ∀ (J : List κ) (C : List (EuclidCoord ι d)),
    (J = [] ∧ C.length = 1) ∨ (C = [] ∧ 1 ≤ J.length ∧ J.length ≤ 6) →
    coefficientSum (polynomialJet P₂ J C) ≤ Λ ∧ coefficientSum (polynomialJet P₄ J C) ≤ Λ ∧
    MemLp (euclidJet err J C 0) ((72 : ℝ≥0) : ℝ≥0∞) (euclidLaw 1 (W 0)) ∧
    euclidLp (euclidLaw 1 (W 0)) 72 (euclidJet err J C 0) ≤ Λ * t ^ 3

variable {d : ℕ} {Λ : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (D : Data d Λ ι κ)

private noncomputable abbrev Data.μ (D : Data d Λ ι κ) : Measure (EuclidCoords ι d) :=
  euclidLaw 1 (D.W 0)

private theorem Data.potential : EuclidPotential (D.W 0) D.γ := D.fam.2.1 0 D.mem0

private theorem Data.prob : IsProbabilityMeasure D.μ :=
  (EuclidNormalize.proof d D.γ 1 (D.W 0) one_pos D.potential).2.2.1

private theorem Data.all (c : EuclidCoord ι d) (s : ℝ≥0) :
    MemLp (fun y => y c) (s : ℝ≥0∞) D.μ := by
  refine (EuclidNormalize.proof d D.γ 1 (D.W 0) one_pos D.potential).2.2.2 _ ?_ s
  simpa only [eval_X] using
    hasPolynomialJets_eval (D.W 0) D.potential.2.1 (X c : MvPolynomial (EuclidCoord ι d) ℝ)

/-- The first derivative of the potential at parameter zero. -/
private theorem Data.coord (j : EuclidCoord ι d) (y : EuclidCoords ι d) :
    Bg.coordDeriv j (D.W 0) y = (D.A *ᵥ y) j + D.t * eval y (pderiv j (sub0 D.P₂)) +
      D.t ^ 2 * eval y (pderiv j (sub0 D.P₄)) + euclidJet D.err [] [j] 0 y := by
  let Q : MvPolynomial (EuclidCoord ι d) ℝ := ∑ a, ∑ c, C (D.A a c / 2) * X a * X c
  let R := Q + C D.t * sub0 D.P₂ + C (D.t ^ 2) * sub0 D.P₄
  have hR : D.err 0 = fun y => D.W 0 y - eval y R := by
    funext z
    have hQ : eval z Q = (∑ a, ∑ c, z a * D.A a c * z c) / 2 := by
      simp only [Q, map_sum, map_mul, eval_C, eval_X, sum_div]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
    rw [D.err_eq]
    simp only [R, map_add, map_mul, eval_C, hQ, eval_sub0, Pi.zero_apply, zero_mul, mul_zero,
      sum_const_zero, zero_div, add_zero]
  have hsym (a c : EuclidCoord ι d) : D.A a c = D.A c a := by
    have h := D.pos.isHermitian.apply c a
    simpa using h
  have hQ : eval y (pderiv j Q) = (D.A *ᵥ y) j := by
    have h1 (a c : EuclidCoord ι d) : eval y (pderiv j (C (D.A a c / 2) * X a * X c)) =
        (if a = j then D.A a c / 2 * y c else 0) +
          (if c = j then D.A a c / 2 * y a else 0) := by
      rw [pderiv_mul, pderiv_C_mul]
      simp only [pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, eval_C]
      split_ifs <;> simp [*]
    simp only [Q, map_sum, h1, sum_add_distrib]
    have h2 : (∑ a, ∑ c, if a = j then D.A a c / 2 * y c else 0) =
        ∑ c, D.A j c / 2 * y c := by
      rw [sum_comm]
      exact sum_congr rfl fun c _ => by simp
    have h3 : (∑ a, ∑ c, if c = j then D.A a c / 2 * y a else 0) =
        ∑ c, D.A j c / 2 * y c := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_ite_eq' univ j (fun c => D.A a c / 2 * y a), ite_eq_left (mem_univ _), hsym]
    rw [h2, h3, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  have hdW : DifferentiableAt ℝ (D.W 0) y :=
    (D.potential.2.1.1.differentiable (by simp)).differentiableAt
  have hdR := (hasFDerivAt_eval R y).differentiableAt
  have hj : euclidJet D.err [] [j] 0 y = Bg.coordDeriv j (D.W 0) y - eval y (pderiv j R) := by
    have h : euclidJet D.err [] [j] 0 y = Bg.coordDeriv j (D.err 0) y := by rfl
    rw [h, hR, ← coordDeriv_eval R j y]
    simp only [Bg.coordDeriv]
    rw [fderiv_fun_sub hdW hdR]
    rfl
  rw [hj]
  simp only [R, map_add, pderiv_C_mul, map_mul, eval_C, hQ]
  ring

/-- The setting of the integration by parts recursion. -/
private noncomputable def Data.setting (D : Data d Λ ι κ) : Setting (EuclidCoord ι d) Λ where
  μ := D.μ
  γ := Bg.gaussianCoords 0 D.A⁻¹
  probμ := D.prob
  probγ := isProbabilityMeasure_gaussianCoords _
  allμ := D.all
  allγ := memLp_gaussian_coord _
  C := D.A⁻¹
  row := D.row
  t := D.t
  t0 := D.t0
  t1 := D.t1
  p := 72
  hp := by norm_num
  mom c := (D.mom c).2
  s₂ := sub0 D.P₂
  s₄ := sub0 D.P₄
  deg₂ := (totalDegree_sub0_le _).trans D.deg₂
  deg₄ := (totalDegree_sub0_le _).trans D.deg₄
  sum₂ i := by
    rw [← polynomialJet_coord]
    exact (D.jet [] [i] (Or.inl ⟨rfl, rfl⟩)).1
  sum₄ i := by
    rw [← polynomialJet_coord]
    exact (D.jet [] [i] (Or.inl ⟨rfl, rfl⟩)).2.1
  r j := euclidJet D.err [] [j] 0
  memr j := (D.jet [] [j] (Or.inl ⟨rfl, rfl⟩)).2.2.1
  boundr j := (D.jet [] [j] (Or.inl ⟨rfl, rfl⟩)).2.2.2
  ibpγ i F := gaussian_ibp D.A D.pos i F
  ibpμ i F := by
    have := D.prob
    have hint (Q : MvPolynomial (EuclidCoord ι d) ℝ) : Integrable (fun y => eval y Q) D.μ :=
      integrable_eval D.all Q
    have hdet : IsUnit D.A.det := isUnit_iff_ne_zero.mpr D.pos.det_pos.ne'
    rw [linear_identity hint D.A hdet]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    let G : MvPolynomial (EuclidCoord ι d) ℝ := rowPoly D.A j
    have hr : MemLp (euclidJet D.err [] [j] 0) 2 D.μ :=
      (D.jet [] [j] (Or.inl ⟨rfl, rfl⟩)).2.2.1.mono_exponent (by norm_num)
    have i1 : Integrable (fun y => eval y F * (D.A *ᵥ y) j) D.μ := by
      simpa only [map_mul, eval_rowPoly] using hint (F * rowPoly D.A j)
    have i2 : Integrable (fun y => eval y F * (D.t * eval y (pderiv j (sub0 D.P₂)) +
        D.t ^ 2 * eval y (pderiv j (sub0 D.P₄)) + euclidJet D.err [] [j] 0 y)) D.μ := by
      have h := (abs_integral_mul_le (memLp_eval D.all F 2)
        (((memLp_eval D.all (pderiv j (sub0 D.P₂)) 2).const_mul D.t).add
          ((memLp_eval D.all (pderiv j (sub0 D.P₄)) 2).const_mul (D.t ^ 2)) |>.add hr)).1
      exact h
    have h := (EuclidIBP.proof d D.γ 1 (D.W 0) (fun y => eval y F) one_pos D.potential
      (hasPolynomialJets_eval (D.W 0) D.potential.2.1 F)) j
    have h3 := h.2.2
    rw [one_mul] at h3
    have h4 : (∫ y, Bg.coordDeriv j (fun y => eval y F) y ∂D.μ) =
        ∫ y, eval y (pderiv j F) ∂D.μ := by
      simp only [coordDeriv_eval]
    have h5 : (∫ y, eval y F * euclidGrad (D.W 0) y j ∂D.μ) =
        (∫ y, eval y F * (D.A *ᵥ y) j ∂D.μ) +
          ∫ y, eval y F * (D.t * eval y (pderiv j (sub0 D.P₂)) +
            D.t ^ 2 * eval y (pderiv j (sub0 D.P₄)) + euclidJet D.err [] [j] 0 y) ∂D.μ := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [euclidGrad, D.coord]
      ring
    rw [h4] at h3
    rw [h3, h5]
    simp only [mul_comm ((D.A *ᵥ _) j)]
    ring

/-- The constant of a block, from the parameter quadratic. -/
private noncomputable def Data.quad (D : Data d Λ ι κ) : MvPolynomial κ ℝ :=
  ∑ k, ∑ l, C (D.S k l / 2) * X k * X l

private theorem Data.eval_quad (θ : κ → ℝ) :
    eval θ D.quad = (∑ k, ∑ l, θ k * D.S k l * θ l) / 2 := by
  simp only [Data.quad, map_sum, map_mul, eval_C, eval_X, sum_div]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring

variable {m : ℕ} (label : Fin m → κ)

private noncomputable abbrev Data.c (D : Data d Λ ι κ) (label : Fin m → κ)
    (u : Finset (Fin m)) : ℝ :=
  eval 0 (dl (u.toList.map label) D.quad)

private noncomputable abbrev Data.q (D : Data d Λ ι κ) (label : Fin m → κ)
    (u : Finset (Fin m)) : MvPolynomial (EuclidCoord ι d) ℝ :=
  sub0 (dl ((u.toList.map label).map Sum.inl) D.P₂)

private noncomputable abbrev Data.r (D : Data d Λ ι κ) (label : Fin m → κ)
    (u : Finset (Fin m)) : MvPolynomial (EuclidCoord ι d) ℝ :=
  sub0 (dl ((u.toList.map label).map Sum.inl) D.P₄)

private noncomputable abbrev Data.e (D : Data d Λ ι κ) (label : Fin m → κ)
    (u : Finset (Fin m)) : EuclidCoords ι d → ℝ :=
  euclidJet D.err (u.toList.map label) [] 0

private noncomputable def Data.Y (D : Data d Λ ι κ) (label : Fin m → κ)
    (u : Finset (Fin m)) : EuclidCoords ι d → ℝ :=
  fun y => D.t * eval y (D.q label u) + (D.t ^ 2 * eval y (D.r label u) + D.e label u y)

private theorem Data.block {u : Finset (Fin m)} (hu : u.Nonempty) (y : EuclidCoords ι d) :
    euclidJet D.W (u.toList.map label) [] 0 y = D.c label u + D.Y label u y := by
  let J := u.toList.map label
  have hJ : J ≠ [] := by
    simpa [J] using hu.ne_empty
  have hU : IsOpen D.U := D.fam.1.1
  let M : MvPolynomial κ ℝ := C ((∑ a, ∑ c, y a * D.A a c * y c) / 2) + D.quad +
    C D.t * spec y D.P₂ + C (D.t ^ 2) * spec y D.P₄
  have hM (θ : κ → ℝ) : D.W θ y = D.err θ y + eval θ M := by
    have h : eval θ M = (∑ a, ∑ c, y a * D.A a c * y c) / 2 +
        (∑ k, ∑ l, θ k * D.S k l * θ l) / 2 +
        D.t * eval (Sum.elim θ y) D.P₂ + D.t ^ 2 * eval (Sum.elim θ y) D.P₄ := by
      simp only [M, map_add, map_mul, eval_C, D.eval_quad, eval_spec]
    rw [D.err_eq, h]
    ring
  have hW : ContDiffOn ℝ ∞ (fun θ => D.W θ y) D.U := by
    have h := D.fam.1.2.1
    refine h.comp (contDiff_prodMk_left y).contDiffOn fun θ hθ => ?_
    exact ⟨hθ, Set.mem_univ _⟩
  have herr : ContDiffOn ℝ ∞ (fun θ => D.err θ y) D.U := by
    have h : (fun θ => D.err θ y) = fun θ => D.W θ y - eval θ M := by
      funext θ
      rw [hM]
      ring
    rw [h]
    exact hW.sub (contDiff_eval_param M).contDiffOn
  have hadd := (paramPartial_add hU herr (contDiff_eval_param M).contDiffOn J).2.2 0 D.mem0
  have hfun : (fun θ => D.W θ y) = fun θ => D.err θ y + eval θ M := funext hM
  have hdl : dl J M = dl J D.quad + C D.t * spec y (dl (J.map Sum.inl) D.P₂) +
      C (D.t ^ 2) * spec y (dl (J.map Sum.inl) D.P₄) := by
    simp only [M, dl_add, dl_C hJ, zero_add, dl_C_mul, dl_spec]
  have heval (R : MvPolynomial (κ ⊕ EuclidCoord ι d) ℝ) :
      eval 0 (spec y R) = eval y (sub0 R) := by
    rw [eval_spec, eval_sub0]
  rw [euclidJet_param, hfun, hadd, paramPartial_eval]
  change _ + eval 0 (dl J M) = _
  rw [← euclidJet_param, hdl]
  simp only [map_add, map_mul, eval_C, heval, Data.Y, Data.c, Data.q, Data.r, Data.e, J]
  ring

private theorem Data.sums {u : Finset (Fin m)} (hu : u.Nonempty) (hm : m ≤ 6) :
    coefficientSum (D.q label u) ≤ Λ ∧ coefficientSum (D.r label u) ≤ Λ ∧
    MemLp (D.e label u) ((72 : ℝ≥0) : ℝ≥0∞) D.μ ∧ euclidLp D.μ 72 (D.e label u) ≤ Λ * D.t ^ 3 := by
  have h1 : 1 ≤ (u.toList.map label).length := by
    simpa using hu.card_pos
  have h2 : (u.toList.map label).length ≤ 6 := by
    have := card_le_univ u
    simp only [Fintype.card_fin] at this
    simpa using this.trans hm
  have h := D.jet _ [] (Or.inr ⟨rfl, h1, h2⟩)
  simp only [polynomialJet_param] at h
  exact h

private theorem Data.degs (u : Finset (Fin m)) :
    (D.q label u).totalDegree ≤ 4 ∧ (D.r label u).totalDegree ≤ 6 :=
  ⟨(totalDegree_sub0_le _).trans ((totalDegree_dl_le _ _).trans D.deg₂),
    (totalDegree_sub0_le _).trans ((totalDegree_dl_le _ _).trans D.deg₄)⟩

private theorem Data.memY {u : Finset (Fin m)} (hu : u.Nonempty) (hm : m ≤ 6) {s : ℝ≥0}
    (hs : s ≤ 72) : MemLp (D.Y label u) (s : ℝ≥0∞) D.μ := by
  have := D.prob
  have he : MemLp (D.e label u) (s : ℝ≥0∞) D.μ :=
    (D.sums label hu hm).2.2.1.mono_exponent (by exact_mod_cast hs)
  exact ((memLp_eval D.all _ s).const_mul D.t).add
    (((memLp_eval D.all _ s).const_mul (D.t ^ 2)).add he)

/-- Norm bounds for the three parts of a block. -/
private theorem Data.norms {u : Finset (Fin m)} (hu : u.Nonempty) (hm : m ≤ 6) (hΛ : 0 ≤ Λ)
    {s : ℝ≥0} (hs1 : 1 ≤ s) (hs : s ≤ 6) :
    euclidLp D.μ s (fun y => eval y (D.q label u)) ≤ Λ * max Λ 1 ^ 4 ∧
    euclidLp D.μ s (fun y => D.t ^ 2 * eval y (D.r label u) + D.e label u y) ≤
      D.t ^ 2 * (Λ * (max Λ 1 ^ 6 + 1)) := by
  have := D.prob
  have hs72 : s ≤ 72 := hs.trans (by norm_num)
  have hsums := D.sums label hu hm
  have h4 : ((4 : ℕ) : ℝ≥0) * s ≤ D.setting.p := by
    change ((4 : ℕ) : ℝ≥0) * s ≤ 72
    calc ((4 : ℕ) : ℝ≥0) * s ≤ ((4 : ℕ) : ℝ≥0) * 6 := by gcongr
      _ ≤ 72 := by norm_num
  have h6 : ((6 : ℕ) : ℝ≥0) * s ≤ D.setting.p := by
    change ((6 : ℕ) : ℝ≥0) * s ≤ 72
    calc ((6 : ℕ) : ℝ≥0) * s ≤ ((6 : ℕ) : ℝ≥0) * 6 := by gcongr
      _ ≤ 72 := by norm_num
  refine ⟨D.setting.norm_eval hs1 _ 4 (D.degs label u).1 h4 hsums.1, ?_⟩
  have hr : euclidLp D.μ s (fun y => eval y (D.r label u)) ≤ Λ * max Λ 1 ^ 6 :=
    D.setting.norm_eval hs1 _ 6 (D.degs label u).2 h6 hsums.2.1
  have he : MemLp (D.e label u) (s : ℝ≥0∞) D.μ :=
    hsums.2.2.1.mono_exponent (by exact_mod_cast hs72)
  have hen : euclidLp D.μ s (D.e label u) ≤ Λ * D.t ^ 2 :=
    (euclidLp_mono' hs72 hsums.2.2.1).trans (hsums.2.2.2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one D.t0 D.t1 (by norm_num)) hΛ))
  refine (euclidLp_add_le' hs1 ((memLp_eval D.all _ s).const_mul (D.t ^ 2)) he).trans ?_
  rw [euclidLp_const_mul', abs_of_nonneg (sq_nonneg _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) hen).trans_eq ?_
  ring

/-- The norm of a whole block is of order t. -/
private theorem Data.normY {u : Finset (Fin m)} (hu : u.Nonempty) (hm : m ≤ 6) (hΛ : 0 ≤ Λ) :
    euclidLp D.μ 6 (D.Y label u) ≤ D.t * constBig Λ := by
  have := D.prob
  have hn := D.norms label hu hm hΛ (s := 6) (by norm_num) le_rfl
  have hq : MemLp (fun y => eval y (D.q label u)) ((6 : ℝ≥0) : ℝ≥0∞) D.μ :=
    memLp_eval D.all _ 6
  have hR : MemLp (fun y => D.t ^ 2 * eval y (D.r label u) + D.e label u y)
      ((6 : ℝ≥0) : ℝ≥0∞) D.μ :=
    ((memLp_eval D.all _ 6).const_mul (D.t ^ 2)).add
      ((D.sums label hu hm).2.2.1.mono_exponent
        (show ((6 : ℝ≥0) : ℝ≥0∞) ≤ ((72 : ℝ≥0) : ℝ≥0∞) by norm_num))
  refine (euclidLp_add_le' (by norm_num) (hq.const_mul D.t) hR).trans ?_
  rw [euclidLp_const_mul', abs_of_nonneg D.t0]
  have h2 : D.t ^ 2 ≤ D.t := by
    simpa using pow_le_pow_of_le_one D.t0 D.t1 (show 1 ≤ 2 by norm_num)
  have hL : (0 : ℝ) ≤ max Λ 1 := zero_le_one.trans (le_max_right _ _)
  have hM : 0 ≤ Λ * (max Λ 1 ^ 6 + 1) := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left hn.1 D.t0)
    (hn.2.trans (mul_le_mul_of_nonneg_right h2 hM))).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ D.t0
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  ring

/-- The covariance of two blocks under the law and under the Gaussian. -/
private theorem Data.cov_bound {u v : Finset (Fin m)} (hu : u.Nonempty) (hv : v.Nonempty)
    (hm : m ≤ 6) (hΛ : 0 ≤ Λ) :
    |cv D.μ (D.Y label u) (D.Y label v) - D.t ^ 2 * cv (Bg.gaussianCoords 0 D.A⁻¹)
      (fun y => eval y (D.q label u)) (fun y => eval y (D.q label v))| ≤
      constCov Λ * D.t ^ 3 := by
  have := D.prob
  let M4 := Λ * max Λ 1 ^ 4
  let M6 := Λ * (max Λ 1 ^ 6 + 1)
  let α := constA Λ 8
  have hα : 0 ≤ α := constA_nonneg hΛ 8
  have hL : (0 : ℝ) ≤ max Λ 1 := zero_le_one.trans (le_max_right _ _)
  have hM4 : 0 ≤ M4 := mul_nonneg hΛ (pow_nonneg hL _)
  have hM6 : 0 ≤ M6 := mul_nonneg hΛ (add_nonneg (pow_nonneg hL _) zero_le_one)
  have hq (w : Finset (Fin m)) : MemLp (fun y => eval y (D.q label w)) 2 D.μ :=
    memLp_eval D.all _ 2
  let R (w : Finset (Fin m)) : EuclidCoords ι d → ℝ :=
    fun y => D.t ^ 2 * eval y (D.r label w) + D.e label w y
  have hR {w : Finset (Fin m)} (hw : w.Nonempty) : MemLp (R w) 2 D.μ :=
    ((memLp_eval D.all _ 2).const_mul (D.t ^ 2)).add
      ((D.sums label hw hm).2.2.1.mono_exponent (by norm_num))
  have hn {w : Finset (Fin m)} (hw : w.Nonempty) :=
    D.norms label hw hm hΛ (s := 2) (by norm_num) (by norm_num)
  have h1 := cv_expand (hq u) (hq v) (hR hu) (hR hv) D.t
  have a1 := abs_cv_le (hq u) (hR hv) (hn hu).1 (hn hv).2
  have a2 := abs_cv_le (hR hu) (hq v) (hn hu).2 (hn hv).1
  have a3 := abs_cv_le (hR hu) (hR hv) (hn hu).2 (hn hv).2
  have hY (w : Finset (Fin m)) : D.Y label w = fun y => D.t * eval y (D.q label w) + R w y := rfl
  -- the comparison of the two covariances of the polynomials
  let T := D.setting
  have hsum {w : Finset (Fin m)} (hw : w.Nonempty) := (D.sums label hw hm).1
  have h8 {w : Finset (Fin m)} : (D.q label w).totalDegree ≤ 8 :=
    (D.degs label w).1.trans (by norm_num)
  have hD1 {w : Finset (Fin m)} (hw : w.Nonempty) : |T.D1 (D.q label w)| ≤ Λ * α * D.t := by
    have h := T.first_order hΛ _ h8 (hsum hw)
    rwa [← mul_assoc] at h
  have hD2 : |T.D1 (D.q label u * D.q label v)| ≤ Λ ^ 2 * α * D.t := by
    have hdeg : (D.q label u * D.q label v).totalDegree ≤ 8 := by
      refine (totalDegree_mul _ _).trans ?_
      have h1 := (D.degs label u).1
      have h2 := (D.degs label v).1
      omega
    have hs : coefficientSum (D.q label u * D.q label v) ≤ Λ ^ 2 := by
      rw [sq]
      exact (csum_mul_le _ _).trans (mul_le_mul (hsum hu) (hsum hv) (csum_nonneg _) hΛ)
    have h := T.first_order hΛ _ hdeg hs
    rwa [← mul_assoc] at h
  have hμ {w : Finset (Fin m)} (hw : w.Nonempty) : |T.Iμ (D.q label w)| ≤ M4 := by
    rw [T.Iμ_apply]
    exact (abs_integral_le_euclidLp (μ := D.μ) (s := 2) (by norm_num) (hq w)).trans (hn hw).1
  have hγ : |T.Iγ (D.q label u)| ≤ M4 + Λ * α := by
    have h : T.Iγ (D.q label u) = T.Iμ (D.q label u) - T.D1 (D.q label u) := by
      rw [T.D1_apply]
      ring
    rw [h]
    refine (abs_sub _ _).trans (add_le_add (hμ hu) ((hD1 hu).trans ?_))
    exact mul_le_of_le_one_right (mul_nonneg hΛ hα) D.t1
  have hdiff : |cv D.μ (fun y => eval y (D.q label u)) (fun y => eval y (D.q label v)) -
      cv (Bg.gaussianCoords 0 D.A⁻¹) (fun y => eval y (D.q label u))
        (fun y => eval y (D.q label v))| ≤
      (Λ ^ 2 * α + Λ * α * M4 + (M4 + Λ * α) * (Λ * α)) * D.t := by
    have e : cv D.μ (fun y => eval y (D.q label u)) (fun y => eval y (D.q label v)) -
        cv (Bg.gaussianCoords 0 D.A⁻¹) (fun y => eval y (D.q label u))
          (fun y => eval y (D.q label v)) =
        T.D1 (D.q label u * D.q label v) - T.D1 (D.q label u) * T.Iμ (D.q label v) -
          T.Iγ (D.q label u) * T.D1 (D.q label v) := by
      simp only [cv, T.D1_apply, T.Iμ_apply, T.Iγ_apply, map_mul]
      change _ = (∫ y, _ ∂D.μ) - (∫ y, _ ∂Bg.gaussianCoords 0 D.A⁻¹) -
        ((∫ y, _ ∂D.μ) - (∫ y, _ ∂Bg.gaussianCoords 0 D.A⁻¹)) * (∫ y, _ ∂D.μ) -
        (∫ y, _ ∂Bg.gaussianCoords 0 D.A⁻¹) *
          ((∫ y, _ ∂D.μ) - (∫ y, _ ∂Bg.gaussianCoords 0 D.A⁻¹))
      ring
    rw [e]
    have b1 : |T.D1 (D.q label u) * T.Iμ (D.q label v)| ≤ Λ * α * D.t * M4 := by
      rw [abs_mul]
      exact mul_le_mul (hD1 hu) (hμ hv) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hΛ hα) D.t0)
    have b2 : |T.Iγ (D.q label u) * T.D1 (D.q label v)| ≤
        (M4 + Λ * α) * (Λ * α * D.t) := by
      rw [abs_mul]
      exact mul_le_mul hγ (hD1 hv) (abs_nonneg _) (add_nonneg hM4 (mul_nonneg hΛ hα))
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hD2 b1))
      b2).trans_eq ?_)
    ring
  have ht3 : D.t ^ 4 ≤ D.t ^ 3 := pow_le_pow_of_le_one D.t0 D.t1 (by norm_num)
  rw [hY u, hY v, h1]
  have key : ∀ a b c₁ c₂ c₃ : ℝ, |c₁| ≤ 2 * (M4 * (D.t ^ 2 * M6)) →
      |c₂| ≤ 2 * (D.t ^ 2 * M6 * M4) → |c₃| ≤ 2 * (D.t ^ 2 * M6 * (D.t ^ 2 * M6)) →
      |a - b| ≤ (Λ ^ 2 * α + Λ * α * M4 + (M4 + Λ * α) * (Λ * α)) * D.t →
      |D.t ^ 2 * a + D.t * c₁ + D.t * c₂ + c₃ - D.t ^ 2 * b| ≤ constCov Λ * D.t ^ 3 := by
    intro a b c₁ c₂ c₃ hc1 hc2 hc3 hab
    have e : D.t ^ 2 * a + D.t * c₁ + D.t * c₂ + c₃ - D.t ^ 2 * b =
        D.t ^ 2 * (a - b) + D.t * c₁ + D.t * c₂ + c₃ := by
      ring
    have d1 : |D.t ^ 2 * (a - b)| ≤
        (Λ ^ 2 * α + Λ * α * M4 + (M4 + Λ * α) * (Λ * α)) * D.t ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul_of_nonneg_left hab (sq_nonneg _)).trans_eq ?_
      ring
    have d2 : |D.t * c₁| ≤ 2 * M4 * M6 * D.t ^ 3 := by
      rw [abs_mul, abs_of_nonneg D.t0]
      refine (mul_le_mul_of_nonneg_left hc1 D.t0).trans_eq ?_
      ring
    have d3 : |D.t * c₂| ≤ 2 * M4 * M6 * D.t ^ 3 := by
      rw [abs_mul, abs_of_nonneg D.t0]
      refine (mul_le_mul_of_nonneg_left hc2 D.t0).trans_eq ?_
      ring
    have d4 : |c₃| ≤ 2 * M6 ^ 2 * D.t ^ 3 := by
      refine hc3.trans ?_
      calc 2 * (D.t ^ 2 * M6 * (D.t ^ 2 * M6)) = 2 * M6 ^ 2 * D.t ^ 4 := by ring
        _ ≤ 2 * M6 ^ 2 * D.t ^ 3 :=
          mul_le_mul_of_nonneg_left ht3 (mul_nonneg zero_le_two (sq_nonneg _))
    rw [e]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add d1 d2)) d3)) d4)).trans_eq ?_
    simp only [constCov, M4, M6, α]
    ring
  exact key _ _ _ _ _ a1 a2 a3 hdiff

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem eval_elim_coord (θ : κ → ℝ) (y : EuclidCoords ι d)
    (P : MvPolynomial (κ ⊕ EuclidCoord ι d) ℝ) :
    eval (Sum.elim θ y) P = eval y (aeval (Sum.elim (fun k => C (θ k)) X) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h : eval y (aeval (Sum.elim (fun k => C (θ k)) X)
        (X k : MvPolynomial (κ ⊕ EuclidCoord ι d) ℝ)) = Sum.elim θ y k := by
      rcases k with k | k <;> simp
    rw [map_mul, map_mul, map_mul, eval_X, hp, h]

/-- The derivative of the Gaussian expression. -/
private theorem Data.gauss (label : Fin m → κ) :
    euclidParamPartial (fun θ =>
      let G := gaussianTerms D.A⁻¹ (fun y => (eval (Sum.elim θ y) D.P₂,
        eval (Sum.elim θ y) D.P₄))
      (∑ k, ∑ l, θ k * D.S k l * θ l) / 2 + D.t * G.1 + D.t ^ 2 * G.2) (List.ofFn label) 0 =
    D.c label univ + D.t * ∫ y, eval y (D.q label univ) ∂Bg.gaussianCoords 0 D.A⁻¹ +
      D.t ^ 2 * ((∫ y, eval y (D.r label univ) ∂Bg.gaussianCoords 0 D.A⁻¹) -
        (∑ u ∈ (univ : Finset (Fin m)).powerset, cv (Bg.gaussianCoords 0 D.A⁻¹)
          (fun y => eval y (D.q label u)) (fun y => eval y (D.q label (univ \ u)))) / 2) := by
  let γ := Bg.gaussianCoords 0 D.A⁻¹
  have := isProbabilityMeasure_gaussianCoords D.A⁻¹
  have hint (Q : MvPolynomial (EuclidCoord ι d) ℝ) : Integrable (fun y => eval y Q) γ :=
    integrable_eval (memLp_gaussian_coord D.A⁻¹) Q
  let H : MvPolynomial κ ℝ := D.quad + C D.t * avg γ D.P₂ +
    C (D.t ^ 2) * (avg γ D.P₄ - C (1 / 2) *
      (avg γ (D.P₂ * D.P₂) - avg γ D.P₂ * avg γ D.P₂))
  have hH : (fun θ =>
      let G := gaussianTerms D.A⁻¹ (fun y => (eval (Sum.elim θ y) D.P₂,
        eval (Sum.elim θ y) D.P₄))
      (∑ k, ∑ l, θ k * D.S k l * θ l) / 2 + D.t * G.1 + D.t ^ 2 * G.2) =
      fun θ => eval θ H := by
    funext θ
    have hv : (∫ y, (eval (Sum.elim θ y) D.P₂ - ∫ z, eval (Sum.elim θ z) D.P₂ ∂γ) ^ 2 ∂γ) =
        eval θ (avg γ (D.P₂ * D.P₂)) - eval θ (avg γ D.P₂) * eval θ (avg γ D.P₂) := by
      rw [eval_avg γ hint, eval_avg γ hint]
      let a := ∫ z, eval (Sum.elim θ z) D.P₂ ∂γ
      have hi (P : MvPolynomial (κ ⊕ EuclidCoord ι d) ℝ) :
          Integrable (fun y => eval (Sum.elim θ y) P) γ := by
        have h : (fun y => eval (Sum.elim θ y) P) =
            fun y => eval y (aeval (Sum.elim (fun k => C (θ k)) X) P) := by
          funext y
          exact eval_elim_coord θ y P
        rw [h]
        exact hint _
      have h1 := hi D.P₂
      have h2 := hi (D.P₂ * D.P₂)
      have hfun : (fun y => (eval (Sum.elim θ y) D.P₂ - a) ^ 2) = fun y =>
          eval (Sum.elim θ y) (D.P₂ * D.P₂) - (2 * a * eval (Sum.elim θ y) D.P₂ - a ^ 2) := by
        funext y
        rw [map_mul]
        ring
      have h3 : Integrable (fun y => 2 * a * eval (Sum.elim θ y) D.P₂ - a ^ 2) γ :=
        (h1.const_mul _).sub (integrable_const _)
      rw [hfun, integral_sub h2 h3, integral_sub (h1.const_mul _) (integrable_const _),
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    have h2 := eval_avg γ hint θ D.P₂
    have h4 := eval_avg γ hint θ D.P₄
    simp only [gaussianTerms]
    change _ + D.t * (∫ y, eval (Sum.elim θ y) D.P₂ ∂γ) + D.t ^ 2 *
      ((∫ y, eval (Sum.elim θ y) D.P₄ ∂γ) -
        (∫ y, (eval (Sum.elim θ y) D.P₂ - ∫ z, eval (Sum.elim θ z) D.P₂ ∂γ) ^ 2 ∂γ) / 2) = _
    rw [hv, ← h2, ← h4]
    simp only [H, map_add, map_sub, map_mul, eval_C, D.eval_quad]
    ring
  rw [hH, paramPartial_eval]
  change eval 0 (dl (List.ofFn label) H) = _
  have havg (u : Finset (Fin m)) (P : MvPolynomial (κ ⊕ EuclidCoord ι d) ℝ) :
      eval 0 (dS label u (avg γ P)) =
        ∫ y, eval y (sub0 (dl ((u.toList.map label).map Sum.inl) P)) ∂γ := by
    rw [dS, dl_avg, eval_zero_avg γ hint]
  have hmul (u v : Finset (Fin m)) :
      eval 0 (avg γ (dS (Sum.inl ∘ label : Fin m → κ ⊕ EuclidCoord ι d) u D.P₂ *
        dS (Sum.inl ∘ label) v D.P₂)) =
      ∫ y, eval y (D.q label u) * eval y (D.q label v) ∂γ := by
    rw [eval_zero_avg γ hint]
    simp only [dS, ← List.map_map, map_mul, Data.q]
  have hsq : eval 0 (dS label univ (avg γ (D.P₂ * D.P₂))) =
      ∑ u ∈ (univ : Finset (Fin m)).powerset,
        ∫ y, eval y (D.q label u) * eval y (D.q label (univ \ u)) ∂γ := by
    have h : dS label univ (avg γ (D.P₂ * D.P₂)) =
        avg γ (dS (Sum.inl ∘ label) univ (D.P₂ * D.P₂)) := by
      rw [dS, dl_avg, dS, List.map_map]
    rw [h, dS_mul, map_sum, map_sum]
    exact sum_congr rfl fun u _ => hmul _ _
  rw [dl_ofFn]
  have hsplit : dS label univ H = dS label univ D.quad + C D.t * dS label univ (avg γ D.P₂) +
      C (D.t ^ 2) * (dS label univ (avg γ D.P₄) - C (1 / 2) *
        (dS label univ (avg γ (D.P₂ * D.P₂)) -
          dS label univ (avg γ D.P₂ * avg γ D.P₂))) := by
    simp only [H, dS, dl_add, dl_C_mul, dl_sub]
  rw [hsplit]
  simp only [map_add, map_sub, map_mul, eval_C]
  rw [havg, havg, hsq, dS_mul, map_sum]
  simp only [map_mul, havg]
  have hc : eval 0 (dS label univ D.quad) = D.c label univ := rfl
  rw [hc]
  simp only [cv, sum_sub_distrib, Data.q, Data.r, γ]
  ring

/-- The term of a partition in the derivative of the free energy. -/
private noncomputable def Data.term (D : Data d Λ ι κ) (label : Fin m → κ)
    (π : Finpartition (univ : Finset (Fin m))) : ℝ :=
  (-1) ^ (π.parts.card - 1) * Bg.jointCumulant D.μ
    (fun B : π.parts => euclidJet D.W (B.1.toList.map label) [] 0)

private theorem card_blocks_le (hm : m ≤ 6) (π : Finpartition (univ : Finset (Fin m))) :
    π.parts.card ≤ 6 := by
  have h := π.card_parts_le_card
  simp only [card_univ, Fintype.card_fin] at h
  omega

private theorem Data.shift (hm : m ≤ 6) (π : Finpartition (univ : Finset (Fin m)))
    (h2 : 2 ≤ π.parts.card) :
    D.term label π = (-1) ^ (π.parts.card - 1) *
      Bg.jointCumulant D.μ (fun B : π.parts => D.Y label B.1) := by
  have := D.prob
  have hBne (B : π.parts) : B.1.Nonempty := π.nonempty_of_mem_parts B.2
  have h6 : (Fintype.card π.parts : ℝ≥0) ≤ 6 := by
    rw [Fintype.card_coe]
    exact_mod_cast card_blocks_le hm π
  unfold Data.term
  congr 1
  exact cumulant_shift (by rwa [Fintype.card_coe]) h6 _ _ (fun B => D.c label B.1)
    (fun B => D.memY label (hBne B) hm (by norm_num)) (fun B y => D.block label (hBne B) y)

private theorem Data.one_block (hne : (univ : Finset (Fin m)).Nonempty) (hm : m ≤ 6) :
    ∑ π ∈ univ.filter (fun π : Finpartition (univ : Finset (Fin m)) => π.parts.card = 1),
      D.term label π = D.c label univ + ∫ y, D.Y label univ y ∂D.μ := by
  have := D.prob
  have huniv : (univ : Finset (Fin m)) ≠ ⊥ := hne.ne_empty
  have hone (π : Finpartition (univ : Finset (Fin m))) (h : π.parts.card = 1) :
      π.parts = {univ} := by
    obtain ⟨B, hB⟩ := card_eq_one.mp h
    have hs := π.sup_parts
    rw [hB, sup_singleton, id_eq] at hs
    rw [hB, hs]
  have hfil : univ.filter (fun π : Finpartition (univ : Finset (Fin m)) => π.parts.card = 1) =
      {Finpartition.indiscrete huniv} := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      exact Finpartition.ext (hone π h)
    · rintro rfl
      exact card_singleton _
  rw [hfil, sum_singleton]
  let π := Finpartition.indiscrete huniv
  have hp : π.parts = {univ} := rfl
  let a : π.parts := ⟨univ, by rw [hp]; exact mem_singleton_self _⟩
  have ha : (univ : Finset π.parts) = {a} := by
    ext B
    simp only [mem_univ, mem_singleton, true_iff]
    apply Subtype.ext
    exact mem_singleton.mp (hp ▸ B.2)
  have hY : Integrable (D.Y label univ) D.μ :=
    (D.memY label hne hm (s := 1) (by norm_num)).integrable (by norm_num)
  change (-1 : ℝ) ^ (π.parts.card - 1) * Bg.jointCumulant D.μ
    (fun B : π.parts => euclidJet D.W (B.1.toList.map label) [] 0) = _
  rw [cumulant_one _ a ha, show π.parts.card = 1 from card_singleton _, Nat.sub_self, pow_zero,
    one_mul]
  have hfa : (fun y => euclidJet D.W (a.1.toList.map label) [] 0 y) =
      fun y => D.c label univ + D.Y label univ y :=
    funext fun y => D.block label hne y
  rw [hfa, integral_add (integrable_const _) hY]
  simp

private theorem Data.two_blocks (hm : m ≤ 6) :
    ∑ π ∈ univ.filter (fun π : Finpartition (univ : Finset (Fin m)) => π.parts.card = 2),
      D.term label π =
    -(∑ u ∈ (univ : Finset (Fin m)).powerset.filter (fun u => u ≠ ∅ ∧ u ≠ univ),
      cv D.μ (D.Y label u) (D.Y label (univ \ u))) / 2 := by
  let cov (u : Finset (Fin m)) : ℝ := cv D.μ (D.Y label u) (D.Y label (univ \ u))
  have hterm (π : Finpartition (univ : Finset (Fin m))) (h : π.parts.card = 2) :
      ∑ B ∈ π.parts, cov B = -(2 * D.term label π) := by
    have hB (B : Finset (Fin m)) (hB : B ∈ π.parts) : cov B = -D.term label π := by
      have htp := two_parts π h hB
      let a : π.parts := ⟨B, hB⟩
      let b : π.parts := ⟨univ \ B, by rw [htp.1]; simp⟩
      have hab : a ≠ b := fun e => htp.2 (congrArg Subtype.val e)
      have hu : (univ : Finset π.parts) = {a, b} := by
        symm
        refine eq_of_subset_of_card_le (subset_univ _) ?_
        rw [card_pair hab, card_univ, Fintype.card_coe, h]
      have hc : D.term label π = -cov B := by
        rw [D.shift label hm π (by omega), cumulant_two _ hab hu, h]
        simp only [cov, cv, a, b]
        ring
      rw [hc, neg_neg]
    rw [sum_congr rfl hB, sum_const, h]
    simp
  have hs := sum_two_parts (I := Fin m) cov
  rw [sum_congr rfl fun π hπ => hterm π (mem_filter.mp hπ).2, sum_neg_distrib,
    ← mul_sum] at hs
  change _ = -(∑ u ∈ (univ : Finset (Fin m)).powerset.filter
    (fun u => u ≠ ∅ ∧ u ≠ univ), cov u) / 2
  rw [← hs]
  ring

private theorem Data.many_blocks (hne : (univ : Finset (Fin m)).Nonempty) (hm : m ≤ 6)
    (hΛ : 0 ≤ Λ) :
    |∑ π ∈ univ.filter (fun π : Finpartition (univ : Finset (Fin m)) =>
      ¬π.parts.card = 1 ∧ ¬π.parts.card = 2), D.term label π| ≤
    (∑ n ∈ range 7, countN n) * constBig Λ ^ 6 * D.t ^ 3 := by
  have := D.prob
  let N (π : Finpartition (univ : Finset (Fin m))) : ℝ :=
    ∑ P : Finpartition (univ : Finset π.parts), ((P.parts.card - 1).factorial : ℝ)
  have hN0 (π) : 0 ≤ N π := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hB1 : 1 ≤ constBig Λ := le_max_right _ _
  have hB0 : 0 ≤ constBig Λ := zero_le_one.trans hB1
  have hbound (π : Finpartition (univ : Finset (Fin m)))
      (h : ¬π.parts.card = 1 ∧ ¬π.parts.card = 2) :
      |D.term label π| ≤ N π * (constBig Λ ^ 6 * D.t ^ 3) := by
    have h0 : π.parts.card ≠ 0 := by
      rw [Ne, card_eq_zero, π.parts_eq_empty_iff]
      exact hne.ne_empty
    have h3 : 3 ≤ π.parts.card := by omega
    have hcard := card_blocks_le hm π
    have hBne (B : π.parts) : B.1.Nonempty := π.nonempty_of_mem_parts B.2
    have h6 : (Fintype.card π.parts : ℝ≥0) ≤ 6 := by
      rw [Fintype.card_coe]
      exact_mod_cast hcard
    have hc := EuclidCumulants.cumulant_bound (μ := D.μ) h6
      (fun B : π.parts => D.Y label B.1) (fun B => D.memY label (hBne B) hm (by norm_num))
    have hp : ∏ B : π.parts, euclidLp D.μ 6 (D.Y label B.1) ≤
        (D.t * constBig Λ) ^ π.parts.card := by
      refine (prod_le_prod₀ (g := fun _ => D.t * constBig Λ)
        (fun _ _ => euclidLp_nonneg' _ _)
        (fun B _ => D.normY label (hBne B) hm hΛ)).trans_eq ?_
      rw [prod_const, card_univ, Fintype.card_coe]
    have hpow : (D.t * constBig Λ) ^ π.parts.card ≤ constBig Λ ^ 6 * D.t ^ 3 := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul (pow_le_pow_right₀ hB1 hcard) (pow_le_pow_of_le_one D.t0 D.t1 h3)
        (pow_nonneg D.t0 _) (pow_nonneg hB0 _)
    rw [D.shift label hm π (by omega), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hc.trans (mul_le_mul_of_nonneg_left (hp.trans hpow) (hN0 π))
  have hZ : 0 ≤ constBig Λ ^ 6 * D.t ^ 3 := mul_nonneg (pow_nonneg hB0 _) (pow_nonneg D.t0 _)
  have hcount : countN m ≤ ∑ n ∈ range 7, countN n :=
    single_le_sum (fun n _ => countN_nonneg n) (mem_range.mpr (by omega))
  calc _ ≤ ∑ π ∈ univ.filter (fun π : Finpartition (univ : Finset (Fin m)) =>
        ¬π.parts.card = 1 ∧ ¬π.parts.card = 2), N π * (constBig Λ ^ 6 * D.t ^ 3) :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun π hπ => hbound π (mem_filter.mp hπ).2)
    _ ≤ ∑ π : Finpartition (univ : Finset (Fin m)), N π * (constBig Λ ^ 6 * D.t ^ 3) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun π _ _ => mul_nonneg (hN0 π) hZ
    _ = countN m * (constBig Λ ^ 6 * D.t ^ 3) := by
        rw [← sum_mul]
        rfl
    _ ≤ (∑ n ∈ range 7, countN n) * constBig Λ ^ 6 * D.t ^ 3 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcount hZ

private theorem Data.main (hΛ : 0 ≤ Λ) (hm1 : 1 ≤ m) (hm : m ≤ 6) (label : Fin m → κ) :
    |euclidParamPartial (fun θ => euclidFreeEnergy 1 (D.W θ)) (List.ofFn label) 0 -
      euclidParamPartial (fun θ =>
        let G := gaussianTerms D.A⁻¹ (fun y => (eval (Sum.elim θ y) D.P₂,
          eval (Sum.elim θ y) D.P₄))
        (∑ k, ∑ l, θ k * D.S k l * θ l) / 2 + D.t * G.1 + D.t ^ 2 * G.2) (List.ofFn label) 0| ≤
      constC Λ * D.t ^ 3 := by
  have := D.prob
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm1⟩, mem_univ _⟩
  let γ := Bg.gaussianCoords 0 D.A⁻¹
  have hF : euclidParamPartial (fun θ => euclidFreeEnergy 1 (D.W θ)) (List.ofFn label) 0 =
      ∑ π, D.term label π :=
    (EuclidLogCumulants.proof d D.γ 1 D.U D.W one_pos D.fam 0 D.mem0 m label hm1).2
  let cov (u : Finset (Fin m)) : ℝ := cv D.μ (D.Y label u) (D.Y label (univ \ u))
  let proper := (univ : Finset (Fin m)).powerset.filter (fun u => u ≠ ∅ ∧ u ≠ univ)
  have h1 := D.one_block label hne hm
  have h2 := D.two_blocks label hm
  let rest := ∑ π ∈ univ.filter (fun π : Finpartition (univ : Finset (Fin m)) =>
    ¬π.parts.card = 1 ∧ ¬π.parts.card = 2), D.term label π
  have h3 : |rest| ≤ (∑ n ∈ range 7, countN n) * constBig Λ ^ 6 * D.t ^ 3 :=
    D.many_blocks label hne hm hΛ
  have hsplit : ∑ π, D.term label π =
      (D.c label univ + ∫ y, D.Y label univ y ∂D.μ) + -(∑ u ∈ proper, cov u) / 2 + rest := by
    rw [← h1, ← h2]
    simp only [rest, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun π _ => ?_
    by_cases ha : π.parts.card = 1
    · simp [ha]
    · by_cases hb : π.parts.card = 2
      · simp [hb]
      · simp [ha, hb]
  -- the mean of the whole block
  let T := D.setting
  have hsums := D.sums label hne hm
  have hmean : (∫ y, D.Y label univ y ∂D.μ) =
      D.t * T.Iμ (D.q label univ) + D.t ^ 2 * T.Iμ (D.r label univ) +
        ∫ y, D.e label univ y ∂D.μ := by
    have iq := (integrable_eval D.all (D.q label univ)).const_mul D.t
    have ir := (integrable_eval D.all (D.r label univ)).const_mul (D.t ^ 2)
    have ie : Integrable (D.e label univ) D.μ := hsums.2.2.1.integrable (by norm_num)
    have ire : Integrable (fun y => D.t ^ 2 * eval y (D.r label univ) + D.e label univ y) D.μ :=
      ir.add ie
    unfold Data.Y
    rw [integral_add iq ire, integral_add ir ie, integral_const_mul, integral_const_mul,
      add_assoc, T.Iμ_apply, T.Iμ_apply]
    rfl
  -- the Gaussian side
  let gc (u : Finset (Fin m)) : ℝ := cv γ (fun y => eval y (D.q label u))
    (fun y => eval y (D.q label (univ \ u)))
  have hq0 : D.q label ∅ = sub0 D.P₂ := by
    simp [Data.q]
  have hgauss : ∑ u ∈ (univ : Finset (Fin m)).powerset, gc u =
      2 * (T.Iγ (D.q label univ * sub0 D.P₂) - T.Iγ (D.q label univ) * T.Iγ (sub0 D.P₂)) +
        ∑ u ∈ proper, gc u := by
    have hp : (univ : Finset (Fin m)).powerset.filter (fun u => ¬(u ≠ ∅ ∧ u ≠ univ)) =
        {∅, univ} := by
      ext u
      simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_insert, mem_singleton,
        not_and_or, not_not]
    rw [← sum_filter_not_add_sum_filter _ (fun u => u ≠ ∅ ∧ u ≠ univ), hp,
      sum_pair hne.ne_empty.symm]
    change _ = _ + ∑ u ∈ proper, gc u
    congr 1
    simp only [gc, sdiff_empty, sdiff_self, bot_eq_empty, hq0, cv, T.Iγ_apply, map_mul]
    change _ = 2 * ((∫ y, _ ∂γ) - (∫ y, _ ∂γ) * ∫ y, _ ∂γ)
    have hcomm : (∫ y, eval y (sub0 D.P₂) * eval y (D.q label univ) ∂γ) =
        ∫ y, eval y (D.q label univ) * eval y (sub0 D.P₂) ∂γ :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
    rw [hcomm]
    ring
  -- assembly
  have hX1 := T.second_order hΛ (D.q label univ) (D.degs label univ).1 hsums.1
  have hX2 := T.first_order hΛ (D.r label univ) ((D.degs label univ).2.trans (by norm_num))
    hsums.2.1
  have hX3 : |∫ y, D.e label univ y ∂D.μ| ≤ Λ * D.t ^ 3 :=
    (abs_integral_le_euclidLp (s := 72) (by norm_num) hsums.2.2.1).trans hsums.2.2.2
  have hX4 : |∑ u ∈ proper, (cov u - D.t ^ 2 * gc u)| ≤ 64 * (constCov Λ * D.t ^ 3) := by
    have hK : 0 ≤ constCov Λ * D.t ^ 3 :=
      mul_nonneg (constCov_nonneg hΛ) (pow_nonneg D.t0 _)
    have hc : (proper.card : ℝ) ≤ 64 := by
      have h : proper.card ≤ 2 ^ m := by
        refine (card_filter_le _ _).trans ?_
        simp
      exact_mod_cast h.trans (Nat.pow_le_pow_right (n := 2) (by norm_num) hm)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul proper _ (constCov Λ * D.t ^ 3) fun u hu => ?_).trans ?_
    · obtain ⟨_, hu0, hu1⟩ := mem_filter.mp hu
      refine D.cov_bound label (nonempty_iff_ne_empty.mpr hu0) ?_ hm hΛ
      rw [sdiff_nonempty]
      exact fun h => hu1 (univ_subset_iff.mp h)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hK
  have hfinal := final_bound D.t0 hX1 hX2 hX3 hX4 h3
  refine le_trans (le_of_eq (congrArg abs ?_)) hfinal
  have hγ (F : MvPolynomial (EuclidCoord ι d) ℝ) :
      (∫ y, eval y F ∂Bg.gaussianCoords 0 D.A⁻¹) = T.Iγ F := by
    rw [T.Iγ_apply]
    rfl
  rw [hF, hsplit, hmean, D.gauss, sum_sub_distrib, ← mul_sum, hγ, hγ]
  change (D.c label univ + (D.t * T.Iμ (D.q label univ) + D.t ^ 2 * T.Iμ (D.r label univ) +
      ∫ y, D.e label univ y ∂D.μ) + -(∑ u ∈ proper, cov u) / 2 + rest) -
    (D.c label univ + D.t * T.Iγ (D.q label univ) + D.t ^ 2 * (T.Iγ (D.r label univ) -
      (∑ u ∈ (univ : Finset (Fin m)).powerset, gc u) / 2)) =
    D.t * T.D2 (D.q label univ) + D.t ^ 2 * T.D1 (D.r label univ) +
      (∫ y, D.e label univ y ∂D.μ) - (∑ u ∈ proper, cov u - D.t ^ 2 * ∑ u ∈ proper, gc u) / 2 +
      rest
  have hs2 : T.s₂ = sub0 D.P₂ := rfl
  have ht : T.t = D.t := rfl
  rw [hgauss, T.D2_apply, T.D1_apply, T.D1_apply, hs2, ht]
  ring

end SigmaModel.GaussianFreeEnergy

namespace SigmaModel

open GaussianFreeEnergy in
public theorem GaussianFreeEnergy.proof : GaussianFreeEnergy.Stmt := by
  intro d
  refine ⟨72, by norm_num, fun Λ hΛ => ⟨constC Λ, constC_pos hΛ.le, ?_⟩⟩
  intro ι κ _ _ _ _ U W γ A S P₂ P₄ t hfam h0 hA hrow ht0 ht1 hd2 hd4 μ err hmom hjet m hm1 hm
    label
  let D : Data d Λ ι κ :=
    { U := U, W := W, γ := γ, A := A, S := S, P₂ := P₂, P₄ := P₄, t := t, fam := hfam,
      mem0 := h0, pos := hA, row := hrow, t0 := ht0, t1 := ht1, deg₂ := hd2, deg₄ := hd4,
      err := err, err_eq := fun _ _ => rfl, mom := hmom, jet := hjet }
  exact D.main hΛ.le hm1 hm label

end SigmaModel
