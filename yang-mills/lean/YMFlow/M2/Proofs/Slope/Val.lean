module

public import YMFlow.M2.Proofs.Slope.Cmp
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Torus.PJ2

/-!
# l.slope, helper: the symbols at `k = 0` (11:423-427)

`h = hcol` is the symbol of `∇^{(t)}`, `E_j` (`EE j`) the embedding of the functions in the component `j`, `F_{ij} = E_iE_jᵀ`,
`Ω = F_{01} - F_{10}`. If `𝒦̂_0 = |k|² + D - hh*` with `D` vanishing to third order and `𝒦̂_1h + {𝒦̂_0,h}_1 = 0`, then
`𝒦̂_1(0) = -(3/2) ad_X Ω` (`K1_zero`); and `{h,h*}_1(0) = -(1/2) ad_X Ω` (`moyal1_hh`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M2.Proofs.Slope

open YMFlow

variable {N : ℕ} {ι κ κ' : Type}

/-! ## The adjoint -/

theorem Sm.conjT {f : Lib.Torus.MF ι κ} (hf : Lib.Torus.Sm f) : Lib.Torus.Sm fun k => (f k).conjTranspose := fun a b =>
  (Complex.conjCLE.contDiff (n := ∞)).comp (hf b a)

theorem momDeriv_conjT {f : Lib.Torus.MF ι κ} (hf : Lib.Torus.Sm f) (j : Dir) :
    momDeriv (fun k => (f k).conjTranspose) j = fun k => (momDeriv f j k).conjTranspose := by
  funext k; ext a b
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hf.hd j k b a)
  exact h.deriv

/-! ## The symbol of `∇` -/

/-- The symbol `h` of `∇^{(t)}` as a function. -/
def hh (N : ℕ) : Lib.Torus.MF (CellIdx 1 N) (FunIdx 1 N) := fun k => Lib.Taylor.hcol k

/-- `E_j`. -/
def EE (N : ℕ) (j : Dir) : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ :=
  fun a a' => if a.2.2 = a'.2 ∧ a.2.1 = j then 1 else 0

theorem sm_hh : Lib.Torus.Sm (hh N) := by
  intro a b
  simp only [hh, Lib.Taylor.hcol, Matrix.of_apply]
  split_ifs
  · have h1 : ContDiff ℝ ∞ fun k : Dir → ℝ => ((k a.2.1 : ℝ) : ℂ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ a.2.1)).mul contDiff_const
    exact h1.cexp.sub contDiff_const
  · exact contDiff_const

theorem hh_zero : hh N 0 = 0 := by
  ext a b; simp [hh, Lib.Taylor.hcol]

theorem momDeriv_hh_zero (j : Dir) : momDeriv (hh N) j 0 = Complex.I • EE N j := by
  ext a b
  simp only [momDeriv, hh, Lib.Taylor.hcol, Matrix.of_apply, EE, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a.2.2 = b.2
  · simp only [h, if_true, true_and]
    have h1 := (hasDerivAt_coord j a.2.1 (0 : Dir → ℝ)).ofReal_comp.mul_const Complex.I
    have h2 := (h1.cexp.sub_const 1).deriv
    rw [h2]
    simp only [zero_smul, add_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    split_ifs <;> simp
  · simp [h]

section Units

theorem EEt_mul_EE (i j : Dir) : (EE N i).conjTranspose * EE N j = if i = j then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, EE]
  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp),
    Finset.sum_eq_single a.2 (fun l _ hl => by simp [hl]) (by simp)]
  have hab : a = b ↔ a.2 = b.2 := ⟨fun h => by rw [h], fun h => Prod.ext (Subsingleton.elim _ _) h⟩
  by_cases hij : i = j
  · simp [hij, Matrix.one_apply, hab]
  · simp [hij]

theorem sum_EE : ∑ j, EE N j * (EE N j).conjTranspose = 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, EE, Fintype.sum_prod_type,
    Fintype.sum_unique]
  have hab : a = b ↔ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 :=
    ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Prod.ext (Subsingleton.elim _ _) (Prod.ext h.1 h.2)⟩
  rw [Finset.sum_eq_single a.2.1 (fun l _ hl => by simp [Ne.symm hl]) (by simp),
    Finset.sum_eq_single a.2.2 (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
  simp only [Matrix.one_apply, hab, and_self, if_true, one_mul]
  simp only [eq_comm (a := b.2.1) (b := a.2.1), eq_comm (a := b.2.2) (b := a.2.2)]
  by_cases h1 : a.2.1 = b.2.1 <;> by_cases h2 : a.2.2 = b.2.2 <;> simp [h1, h2]

/-- `F_{ij} = E_i E_jᵀ`. -/
def FF (N : ℕ) (i j : Dir) : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ := EE N i * (EE N j).conjTranspose

theorem FF_mul_EE (i j l : Dir) : FF N i j * EE N l = if j = l then EE N i else 0 := by
  rw [FF, Matrix.mul_assoc, EEt_mul_EE]
  split_ifs <;> simp

/-- `Ω = e₁e₂ᵀ - e₂e₁ᵀ`. -/
def Om (N : ℕ) : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ := FF N 0 1 - FF N 1 0

theorem FF_apply (i j : Dir) (a b : CellIdx 1 N) :
    FF N i j a b = if a.2.2 = b.2.2 ∧ a.2.1 = i ∧ b.2.1 = j then 1 else 0 := by
  simp only [FF, Matrix.mul_apply, Matrix.conjTranspose_apply, EE, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_eq_single a.2.2 (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
  by_cases h1 : a.2.1 = i <;> by_cases h2 : a.2.2 = b.2.2 <;> by_cases h3 : b.2.1 = j <;>
    simp [h1, h2, h3, eq_comm]

end Units

theorem dh_dhH (i j : Dir) : momDeriv (hh N) i 0 * momDeriv (fun k => (hh N k).conjTranspose) j 0 = FF N i j := by
  rw [momDeriv_conjT sm_hh]
  simp only [momDeriv_hh_zero, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, FF]
  simp

/-- `{h, h*}_1(0) = -(1/2) ad_X Ω` (11:427). -/
theorem moyal1_hh (A : Matrix (CellIdx 1 N) (CellIdx 1 N) ℝ) :
    moyal1 A (hh N) (fun k => (hh N k).conjTranspose) 0 = (-(1 / 2 : ℂ)) • (A.map ((↑) : ℝ → ℂ) * Om N) := by
  simp only [moyal1, dh_dhH, adLeftC, Om]

/-! ## `𝒦̂_1(0)` -/

theorem dHH_zero (i : Dir) : momDeriv (fun k => hh N k * (hh N k).conjTranspose) i 0 = 0 := by
  rw [Lib.Torus.momDeriv_mul sm_hh (YMFlow.M2.Proofs.Slope.Sm.conjT sm_hh)]
  simp [hh_zero]

theorem d2HH_zero (i j : Dir) :
    momDeriv (momDeriv (fun k => hh N k * (hh N k).conjTranspose) i) j 0 = FF N i j + FF N j i := by
  have s := sm_hh (N := N)
  rw [Lib.Torus.momDeriv_mul s (YMFlow.M2.Proofs.Slope.Sm.conjT s), Lib.Torus.momDeriv_add ((s.deriv i).mul (YMFlow.M2.Proofs.Slope.Sm.conjT s)) (s.mul ((YMFlow.M2.Proofs.Slope.Sm.conjT s).deriv i)),
    Lib.Torus.momDeriv_mul (s.deriv i) (YMFlow.M2.Proofs.Slope.Sm.conjT s), Lib.Torus.momDeriv_mul s ((YMFlow.M2.Proofs.Slope.Sm.conjT s).deriv i)]
  simp only [dh_dhH, hh_zero, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]

/-- The derivatives of `𝒦̂_0 = |k|² + D - hh*` at `0`. -/
theorem dK0 {D K0 : Lib.Torus.MF (CellIdx 1 N) (CellIdx 1 N)} (hD : Lib.Torus.Sm D) (d1 : ∀ j, momDeriv D j 0 = 0)
    (d2 : ∀ j i, momDeriv (momDeriv D j) i 0 = 0)
    (hK : ∀ k, K0 k = mS (CellIdx 1 N) 0 k + D k + (-1 : ℂ) • (hh N k * (hh N k).conjTranspose)) (i j : Dir) :
    momDeriv K0 i 0 = 0 ∧
      momDeriv (momDeriv K0 i) j 0 = ((if i = j then 2 else 0 : ℝ) : ℂ) • 1 - (FF N i j + FF N j i) := by
  have s := sm_hh (N := N)
  have sH := s.mul (YMFlow.M2.Proofs.Slope.Sm.conjT s)
  have sm := sm_mS (ι := CellIdx 1 N) 0
  have e1 : ∀ i, momDeriv K0 i = fun k => (momDeriv (mS (CellIdx 1 N) 0) i k + momDeriv D i k) +
      (-1 : ℂ) • momDeriv (fun k => hh N k * (hh N k).conjTranspose) i k := fun i => by
    rw [show K0 = _ from funext hK, Lib.Torus.momDeriv_add (sm.add hD) (sH.smul _), Lib.Torus.momDeriv_add sm hD, Lib.Torus.momDeriv_smul _ sH]
  constructor
  · rw [e1]
    beta_reduce
    rw [dHH_zero, d1, momDeriv_mS]
    simp
  · rw [e1, Lib.Torus.momDeriv_add ((sm.deriv i).add (hD.deriv i)) ((sH.deriv i).smul _),
      Lib.Torus.momDeriv_add (sm.deriv i) (hD.deriv i), Lib.Torus.momDeriv_smul _ (sH.deriv i)]
    beta_reduce
    rw [d2HH_zero, d2, momDeriv2_mS, add_zero, neg_one_smul, ← sub_eq_add_neg]

/-- **`𝒦̂_1(0) = -(3/2) ad_X Ω`** (11:425-427). -/
theorem K1_zero (A : Matrix (CellIdx 1 N) (CellIdx 1 N) ℝ) {D K0 K1 : Lib.Torus.MF (CellIdx 1 N) (CellIdx 1 N)} (hD : Lib.Torus.Sm D)
    (d1 : ∀ j, momDeriv D j 0 = 0) (d2 : ∀ j i, momDeriv (momDeriv D j) i 0 = 0)
    (hK : ∀ k, K0 k = mS (CellIdx 1 N) 0 k + D k + (-1 : ℂ) • (hh N k * (hh N k).conjTranspose))
    (s0 : Lib.Torus.Sm K0) (s1 : Lib.Torus.Sm K1) (h : ∀ k, K1 k * hh N k + moyal1 A K0 (hh N) k = 0) :
    K1 0 = (-(3 / 2 : ℂ)) • (A.map ((↑) : ℝ → ℂ) * Om N) := by
  have s := sm_hh (N := N)
  set M := A.map ((↑) : ℝ → ℂ)
  have hK0 := dK0 hD d1 d2 hK
  -- the derivative of the identity at `0`
  have key : ∀ j, K1 0 * EE N j = (1 / 2 : ℂ) • (M * ((if (0 : Dir) = j then (3 : ℂ) else 0) • EE N 1 -
      (if (1 : Dir) = j then (3 : ℂ) else 0) • EE N 0)) := by
    intro j
    have sA := (s0.deriv 0).mul (s.deriv 1)
    have sB := (s0.deriv 1).mul (s.deriv 0)
    have e : (fun k => K1 k * hh N k) = fun k => (1 / 2 : ℂ) • (M * (momDeriv K0 0 k * momDeriv (hh N) 1 k +
        (-1 : ℂ) • (momDeriv K0 1 k * momDeriv (hh N) 0 k))) := by
      funext k
      rw [eq_neg_of_add_eq_zero_left (h k)]
      simp only [moyal1, adLeftC]
      rw [neg_smul, neg_neg, neg_one_smul, ← sub_eq_add_neg]
    have e2 := congrFun (congrArg (fun f => momDeriv f j) e) 0
    beta_reduce at e2
    rw [Lib.Torus.momDeriv_mul s1 s, Lib.Torus.momDeriv_smul _ ((Lib.Torus.sm_const M).mul (sA.add (sB.smul _))),
      Lib.Torus.momDeriv_mul (Lib.Torus.sm_const M) (sA.add (sB.smul _)), Lib.Torus.momDeriv_add sA (sB.smul _), Lib.Torus.momDeriv_smul _ sB,
      Lib.Torus.momDeriv_mul (s0.deriv 0) (s.deriv 1), Lib.Torus.momDeriv_mul (s0.deriv 1) (s.deriv 0), Lib.Torus.momDeriv_const] at e2
    beta_reduce at e2
    rw [hh_zero, (hK0 0 j).1, (hK0 1 j).1, (hK0 0 j).2, (hK0 1 j).2] at e2
    simp only [momDeriv_hh_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_smul] at e2
    simp only [smul_comm _ Complex.I, ← smul_add, Matrix.mul_smul M Complex.I] at e2
    have e3 := smul_right_injective (M := Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ) Complex.I_ne_zero e2
    rw [e3]
    congr 2
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, FF_mul_EE]
    have h01 : (0 : Dir) ≠ 1 := by decide
    have h10 : (1 : Dir) ≠ 0 := by decide
    simp only [h01, h10, if_false, add_zero]
    by_cases hj : (0 : Dir) = j
    · subst hj
      simp only [if_true, h01, h10, if_false]
      push_cast
      module
    · by_cases hj' : (1 : Dir) = j
      · subst hj'
        simp only [if_true, h01, h10, if_false]
        push_cast
        module
      · have hj1 : j ≠ 1 := Ne.symm hj'
        have hj0 : j ≠ 0 := Ne.symm hj
        simp [hj, hj', hj1, hj0]
  calc K1 0 = ∑ j, K1 0 * EE N j * (EE N j).conjTranspose := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_sum, sum_EE, Matrix.mul_one]
    _ = _ := by
        simp only [key, Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul]
        rw [← Finset.smul_sum, ← Matrix.mul_sum, Finset.sum_sub_distrib]
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Om, FF, FF, ← smul_sub, Matrix.mul_smul, smul_smul, ← neg_sub (EE N 1 * _), Matrix.mul_neg, smul_neg,
          neg_smul, neg_neg]
        congr 1
        norm_num

end YMFlow.M2.Proofs.Slope
