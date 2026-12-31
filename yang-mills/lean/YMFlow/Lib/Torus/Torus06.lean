module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02

/-!
# YMFlow.Lib.Torus.Torus06

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Km.Tjz`
- `YMFlow.M1.Proofs.KmStrip.Shift`
- `YMFlow.M1.Proofs.Normal.Form`
- `YMFlow.M1.Proofs.Normal.Quad`
- `YMFlow.M1.Proofs.Normal.Symb`
- `YMFlow.M1.Proofs.PerRule.Shift`
- `YMFlow.M1.Proofs.Symbols.Alias`
- `YMFlow.M1.Proofs.Taylor.Phi`
- `YMFlow.M2.Proofs.ScalingAll.Four.Ext`
- `YMFlow.M1.Proofs.Data.PartE`
- `YMFlow.M1.Proofs.DerivNorm.TorusLip`
- `YMFlow.M1.Proofs.Fluctuation.QF`
- `YMFlow.M1.Proofs.Km.Ghat`
- `YMFlow.M1.Proofs.Legendre.Meas`
- `YMFlow.M1.Proofs.PerRule.Form`
- `YMFlow.M1.Proofs.Data.Terms`
- `YMFlow.M1.Proofs.DerivNorm.Torus`
- `YMFlow.M1.Proofs.Km.Closed`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexConjugate

theorem sigmaA_sq (ℓ : ℕ) (z : ℤ) (w : ℂ) :
    sigmaA ℓ z w ^ 2 = dirichletAvg ℓ ((w + 2 * Real.pi * z) / ℓ) ^ 2 := by
  unfold sigmaA
  have h : ((-1 : ℂ) ^ z) ^ 2 = 1 := by
    rcases Int.even_or_odd z with h | h
    · rw [Even.neg_one_zpow h]; norm_num
    · rw [Odd.neg_one_zpow h]; norm_num
  rw [mul_pow, h, one_mul]

/-- `D_{ℓ_j}(κ_{z,α})` with `κ_z = (k + 2πz)/ℓ_j`. -/
def dk (b j : ℕ) (k : Dir → ℝ) (z : Pt ℤ) (α : Dir) : ℂ :=
  dirichletAvg (b ^ j) ((fineMom b j k z α : ℝ) : ℂ)

theorem fineMom_cast (b j : ℕ) (k : Dir → ℝ) (z : Pt ℤ) (α : Dir) :
    ((fineMom b j k z α : ℝ) : ℂ) = ((k α : ℂ) + 2 * Real.pi * ((z α : ℤ) : ℂ)) / ((b ^ j : ℕ) : ℂ) := by
  unfold fineMom
  push_cast
  ring

theorem sigma_dk (b j : ℕ) (k : Dir → ℝ) (z : Pt ℤ) (α : Dir) :
    sigmaA (b ^ j) (z α) (k α : ℂ) ^ 2 = dk b j k z α ^ 2 := by
  rw [sigmaA_sq, dk, fineMom_cast]

theorem tjz_eq_dk (b r j : ℕ) (k : Dir → ℝ) (z : Pt ℤ) :
    tjz b r j z (realK k) = diagonal fun i =>
      (ellC b j)⁻¹ ^ 2 * dk b j k z i ^ 2 * ∏ α, (dk b j k z α ^ 2) ^ r := by
  unfold tjz
  congr 1
  funext i
  have hp : ∏ α, sigmaA (b ^ j) (z α) (realK k α) ^ (2 * r) = ∏ α, (dk b j k z α ^ 2) ^ r :=
    Finset.prod_congr rfl fun α _ => by rw [pow_mul, ← sigma_dk b j k z α]; rfl
  simp only [realK, sigma_dk] at hp ⊢
  rw [hp]

theorem exp_mul_star (κ : ℝ) (h : ℕ) :
    Complex.exp (Complex.I * (h : ℂ) * (κ : ℂ)) * star (Complex.exp (Complex.I * (h : ℂ) * (κ : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have : Complex.I * (h : ℂ) * (κ : ℂ) + (starRingEnd ℂ) (Complex.I * (h : ℂ) * (κ : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    ring
  rw [this, Complex.exp_zero]

/-- `ℓ_j⁻⁴ T̂_j(k_z) T̂_j(k_z)* = t_{j,z}(k)`. -/
theorem conj_term {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℝ) (z : Pt ℤ) :
    (ellC b j)⁻¹ ^ 4 • (That b r j (realK (fineMom b j k z)) *
      (That b r j (realK (fineMom b j k z)))ᴴ) = tjz b r j z (realK k) := by
  obtain ⟨h, hh⟩ := odd_half (hb.pow (n := j))
  have hℓ : ellC b j = ((2 * h + 1 : ℕ) : ℂ) := by unfold ellC; rw [← hh]
  have hne : ellC b j ≠ 0 := by rw [hℓ]; exact Nat.cast_ne_zero.2 (by omega)
  have hreal : ∀ α, star (dk b j k z α) = dk b j k z α := fun α =>
    dirichletAvg_conj (b ^ j) (fineMom b j k z α)
  have hS : ∀ i, ∑ n ∈ Finset.range (b ^ j),
      Complex.exp (Complex.I * (n : ℂ) * (realK (fineMom b j k z) i)) =
      Complex.exp (Complex.I * (h : ℂ) * (fineMom b j k z i : ℂ)) * ellC b j * dk b j k z i :=
    fun i => by
    have := sum_range_eq h (fineMom b j k z i : ℂ)
    rw [← hh] at this
    exact this
  have hw : whatJ b r j (realK (fineMom b j k z)) = ∏ α, dk b j k z α ^ r := rfl
  have hws : star (∏ α, dk b j k z α ^ r) = ∏ α, dk b j k z α ^ r := by
    rw [star_prod]
    exact Finset.prod_congr rfl fun α _ => by rw [star_pow, hreal]
  have hw2 : ∏ α, (dk b j k z α ^ 2) ^ r = (∏ α, dk b j k z α ^ r) * ∏ α, dk b j k z α ^ r := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ => by ring
  unfold That
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, tjz_eq_dk, ← diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply, hw, hS, star_mul', hws, hw2]
  have hE := exp_mul_star (fineMom b j k z i) h
  have hc : star (ellC b j) = ellC b j := by unfold ellC; exact star_natCast _
  rw [hc, hreal]
  set E := Complex.exp (Complex.I * (h : ℂ) * (fineMom b j k z i : ℂ))
  set W := ∏ α, dk b j k z α ^ r
  set d := dk b j k z i
  set ℓ := ellC b j
  have : ℓ⁻¹ ^ 4 * (W * (E * ℓ * d) * (W * (star E * ℓ * d))) =
      (E * star E) * (ℓ⁻¹ ^ 4 * ℓ ^ 2) * (W * W) * d ^ 2 := by ring
  rw [this, hE]
  field_simp

theorem hsq_le (κ : Dir → ℝ) : hsq κ ≤ ∑ i, κ i ^ 2 := by
  rw [YMFlow.Lib.Misc.hsq_eq_Symbols]
  exact Finset.sum_le_sum fun i _ => YMFlow.Lib.Misc.two_sub_le _

/-- `D_z(k) = |h(k_z)|²`. -/
theorem dz_eq (b m : ℕ) (k : Dir → ℝ) (z : Pt ℤ) :
    Dz b m z (realK k) = ((hsq (fineMom b m k z) : ℝ) : ℂ) := by
  have key : ∀ y : ℂ, 4 * Complex.sin y ^ 2 = 2 - 2 * Complex.cos (2 * y) := fun y => by
    rw [Complex.cos_two_mul]
    linear_combination 4 * Complex.sin_sq_add_cos_sq y
  rw [YMFlow.Lib.Misc.hsq_eq_Symbols]
  unfold Dz
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (realK k i + 2 * Real.pi * (z i : ℂ)) / (2 * ellC b m) = (fineMom b m k z i : ℂ) / 2 := by
    rw [fineMom_cast]; unfold ellC realK; ring
  rw [this, key, mul_div_cancel₀ _ (two_ne_zero)]

theorem ellC_succ (b j : ℕ) : ellC b (j + 1) = ellC b 1 * ellC b j := by
  unfold ellC; push_cast; ring

theorem fineMom_alias (b m : ℕ) (hb : b ≠ 0) (k : Dir → ℝ) (z₁ z₂ : Pt ℤ) :
    fineMom b m (fineMom b 1 k z₁) z₂ = fineMom b (m + 1) k (z₁ + (b : ℤ) • z₂) := by
  funext α
  unfold fineMom
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one]
  push_cast
  have : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have h2 : (b : ℝ) ^ m ≠ 0 := pow_ne_zero _ this
  rw [pow_succ]
  field_simp
  ring

theorem dz_alias {b : ℕ} (hb : b ≠ 0) (m : ℕ) (k : Dir → ℝ) (z₁ z₂ : Pt ℤ) :
    Dz b m z₂ (realK (fineMom b 1 k z₁)) = Dz b (m + 1) (z₁ + (b : ℤ) • z₂) (realK k) := by
  rw [dz_eq, dz_eq, fineMom_alias b m hb]

theorem dirichletAvg_one (u : ℂ) : dirichletAvg 1 u = 1 := by
  simp [dirichletAvg]

theorem tjz_zero_zero (b r : ℕ) (k : Dir → ℂ) : tjz b r 0 0 k = 1 := by
  unfold tjz
  simp only [pow_zero, sigmaA, dirichletAvg_one]
  simp [ellC]

theorem centredCube_one : centredCube 1 = {0} := by
  ext z
  simp only [centredCube, Fintype.mem_piFinset, Finset.mem_singleton]
  constructor
  · intro h; funext α; have := h α; simp at this; simpa using this
  · intro h α; rw [h]; simp

theorem fineMom_add_int (b m : ℕ) (k : Dir → ℝ) (z n : Pt ℤ) :
    fineMom b m (k + fun α => 2 * Real.pi * (n α : ℝ)) z = fineMom b m k (z + n) := by
  funext α
  unfold fineMom
  simp only [Pi.add_apply]
  push_cast
  ring_nf

theorem fineMom_period (b m : ℕ) (hb : b ≠ 0) (k : Dir → ℝ) (z q : Pt ℤ) :
    fineMom b m k (z + ((b ^ m : ℕ) : ℤ) • q) =
      fineMom b m k z + fun α => 2 * Real.pi * (q α : ℝ) := by
  funext α
  unfold fineMom
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  have : (b : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hb)
  field_simp
  ring

theorem tjz_shift (b r j : ℕ) (k : Dir → ℝ) (z n : Pt ℤ) :
    tjz b r j z (realK (k + fun α => 2 * Real.pi * (n α : ℝ))) = tjz b r j (z + n) (realK k) := by
  rw [tjz_eq_dk, tjz_eq_dk]
  unfold dk
  simp only [fineMom_add_int]

theorem dz_shift (b m : ℕ) (k : Dir → ℝ) (z n : Pt ℤ) :
    Dz b m z (realK (k + fun α => 2 * Real.pi * (n α : ℝ))) = Dz b m (z + n) (realK k) := by
  rw [dz_eq, dz_eq, fineMom_add_int]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow MeasureTheory

theorem volume_real_kbox : volume.real kbox = (2 * Real.pi) ^ 4 := by
  unfold kbox Measure.real
  rw [Real.volume_Icc_pi_toReal (fun _ => by linarith [Real.pi_pos])]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

/-- `e ↦ e + v` is a bijection from `X` onto `X + v`. -/
def shiftEquiv_Normal (v : Pt ℤ) (X : Finset (Link ℤ)) : X ≃ shiftLinks v X :=
  Equiv.ofBijective (fun e => ⟨YMFlow.Lib.Misc.tl v e.1, (YMFlow.Lib.Misc.mem_shiftLinks v X e.1).2 e.2⟩)
    ⟨fun a b h => Subtype.ext (YMFlow.Lib.Misc.tl_injective v (congrArg Subtype.val h)), fun f => by
      obtain ⟨f, hf⟩ := f
      unfold shiftLinks at hf
      rw [Finset.mem_image] at hf
      obtain ⟨e, he, rfl⟩ := hf
      exact ⟨⟨e, he⟩, rfl⟩⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

/-- The pulled finitely supported field: `A_σ(σ e) = s_e A(e)`. -/
def pullFin (σ : PointSym) (A : Link ℤ →₀ ℝ) : Link ℤ →₀ ℝ :=
  Finsupp.onFinset (A.support.image (YMFlow.Lib.LatticeSym.linkMap σ)) (fun f => YMFlow.Lib.LatticeSym.sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) f) * A (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) f))
    (by
      intro f hf
      rw [Finset.mem_image]
      refine ⟨YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) f, ?_, YMFlow.Lib.LatticeSym.lk_lk_inv σ f⟩
      rw [Finsupp.mem_support_iff]
      intro h
      apply hf
      simp [h])

theorem pullFin_apply (σ : PointSym) (A : Link ℤ →₀ ℝ) (e : Link ℤ) :
    pullFin σ A (YMFlow.Lib.LatticeSym.linkMap σ e) = YMFlow.Lib.LatticeSym.sg σ e * A e := by
  simp only [pullFin, Finsupp.onFinset_apply, YMFlow.Lib.LatticeSym.lk_inv_lk]

theorem quad_pull (σ : PointSym) (K : Kern) (A : Link ℤ →₀ ℝ) :
    Kern.quad (Kern.pull σ K) A = Kern.quad K (pullFin σ A) := by
  rw [YMFlow.Lib.Misc.quad_eq_sum_superset K (pullFin σ A) (A.support.image (YMFlow.Lib.LatticeSym.linkMap σ)) (Finsupp.support_onFinset_subset)]
  rw [Finset.sum_image (fun a _ b _ h => YMFlow.Lib.LatticeSym.lk_injective σ h)]
  unfold Kern.quad
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_image (fun a _ b _ h => YMFlow.Lib.LatticeSym.lk_injective σ h)]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [pullFin_apply, pullFin_apply]
  show A e * (YMFlow.Lib.LatticeSym.sg σ e * YMFlow.Lib.LatticeSym.sg σ e' * K (YMFlow.Lib.LatticeSym.linkMap σ e) (YMFlow.Lib.LatticeSym.linkMap σ e')) * A e' = _
  ring

theorem curlSq_pullFin (σ : PointSym) (A : Link ℤ →₀ ℝ) : curlSq (pullFin σ A) = curlSq A := by
  rw [← curlKern_quad, ← curlKern_quad, ← quad_pull, YMFlow.Lib.Resolvent.curlKern_symInv]

theorem quad_pointAvg (K : Kern) (A : Link ℤ →₀ ℝ) :
    Kern.quad (Kern.pointAvg K) A =
      (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym, Kern.quad K (pullFin σ A) := by
  simp only [← quad_pull]
  have h : ∀ e e' : Link ℤ, A e * Kern.pointAvg K e e' * A e' =
      ∑ σ : PointSym, (Fintype.card PointSym : ℝ)⁻¹ * (A e * Kern.pull σ K e e' * A e') := by
    intro e e'
    unfold Kern.pointAvg
    rw [mul_comm (A e), mul_assoc, mul_comm (A e), ← Finset.mul_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  unfold Kern.quad
  simp only [h]
  have h2 : ∀ g : PointSym → Link ℤ → Link ℤ → ℝ,
      ∑ e ∈ A.support, ∑ e' ∈ A.support, ∑ σ, g σ e e' =
        ∑ σ, ∑ e ∈ A.support, ∑ e' ∈ A.support, g σ e e' := fun g =>
    calc _ = ∑ e ∈ A.support, ∑ σ, ∑ e' ∈ A.support, g σ e e' :=
          Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]

theorem bounds_pointAvg {c C : ℝ} (K : Kern)
    (hK : ∀ A : Link ℤ →₀ ℝ, c * curlSq A ≤ K.quad A ∧ K.quad A ≤ C * curlSq A)
    (A : Link ℤ →₀ ℝ) :
    c * curlSq A ≤ (Kern.pointAvg K).quad A ∧ (Kern.pointAvg K).quad A ≤ C * curlSq A := by
  rw [quad_pointAvg]
  have h384 : (Fintype.card PointSym : ℝ) ≠ 0 := by rw [card_pointSym]; norm_num
  have hpos : (0 : ℝ) < (Fintype.card PointSym : ℝ)⁻¹ := by rw [card_pointSym]; norm_num
  constructor
  · calc c * curlSq A = (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym, c * curlSq (pullFin σ A) := by
          simp only [curlSq_pullFin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
      _ ≤ _ := by
          gcongr with σ
          exact (hK _).1
  · calc (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym, Kern.quad K (pullFin σ A)
        ≤ (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym, C * curlSq (pullFin σ A) := by
          gcongr with σ
          exact (hK _).2
      _ = _ := by
          simp only [curlSq_pullFin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp

theorem dot_ap (σ : PointSym) (k : Dir → ℝ) (y : Pt ℤ) :
    kdot k (YMFlow.Lib.LatticeSym.ap (inversePointSym σ) y) = kdot (YMFlow.Lib.LatticeSym.ap σ k) y := by
  unfold kdot
  simp only [YMFlow.Lib.LatticeSym.ap_def, inversePointSym]
  rw [← Equiv.sum_comp σ.1 (fun b => (if σ.2 b then (-1 : ℝ) else 1) * k (σ.1.symm b) * (y b : ℝ))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.symm_apply_apply, Equiv.symm_symm]
  split_ifs <;> simp

/-- The bijection `w ↦ σ⁻¹(w - c)` of `ℤ⁴`. -/
def apShift (σ : PointSym) (c : Pt ℤ) : Pt ℤ ≃ Pt ℤ where
  toFun w := YMFlow.Lib.LatticeSym.ap (inversePointSym σ) (w - c)
  invFun z := YMFlow.Lib.LatticeSym.ap σ z + c
  left_inv w := by simp [YMFlow.Lib.LatticeSym.ap_inv_ap]
  right_inv z := by simp [YMFlow.Lib.LatticeSym.ap_ap_inv]

theorem kernel_pull_term (σ : PointSym) (K : Kern) (hK : K.TransInv) (i i' : Dir) (z : Pt ℤ) :
    Kern.pull σ K (0, i) (z, i') = YMFlow.Lib.LatticeSym.sg σ (0, i) * YMFlow.Lib.LatticeSym.sg σ (z, i') *
      K (0, σ.1 i) (YMFlow.Lib.LatticeSym.ap σ z + (YMFlow.Lib.Resolvent.fl σ (σ.1 i) - YMFlow.Lib.Resolvent.fl σ (σ.1 i')), σ.1 i') := by
  show YMFlow.Lib.LatticeSym.sg σ (0, i) * YMFlow.Lib.LatticeSym.sg σ (z, i') * K (YMFlow.Lib.LatticeSym.linkMap σ (0, i)) (YMFlow.Lib.LatticeSym.linkMap σ (z, i')) = _
  rw [YMFlow.Lib.Resolvent.lk_eq, YMFlow.Lib.Resolvent.lk_eq, YMFlow.Lib.LatticeSym.ap_zero']
  congr 1
  have h := hK (-YMFlow.Lib.Resolvent.fl σ (σ.1 i)) (0, σ.1 i) (YMFlow.Lib.LatticeSym.ap σ z + (YMFlow.Lib.Resolvent.fl σ (σ.1 i) - YMFlow.Lib.Resolvent.fl σ (σ.1 i')), σ.1 i')
  rw [← h]
  have e1 : (0 - YMFlow.Lib.Resolvent.fl σ (σ.1 i) : Pt ℤ) = 0 + -YMFlow.Lib.Resolvent.fl σ (σ.1 i) := by abel
  have e2 : YMFlow.Lib.LatticeSym.ap σ z - YMFlow.Lib.Resolvent.fl σ (σ.1 i') =
      YMFlow.Lib.LatticeSym.ap σ z + (YMFlow.Lib.Resolvent.fl σ (σ.1 i) - YMFlow.Lib.Resolvent.fl σ (σ.1 i')) + -YMFlow.Lib.Resolvent.fl σ (σ.1 i) := by abel
  rw [e1, e2]

theorem ewave_ap (σ : PointSym) (k : Dir → ℝ) (y : Pt ℤ) :
    ewave k (YMFlow.Lib.LatticeSym.ap (inversePointSym σ) y) = ewave (YMFlow.Lib.LatticeSym.ap σ k) y := by
  unfold ewave
  rw [dot_ap]

theorem symbolK_pull (σ : PointSym) (K : Kern) (hK : K.TransInv) (k : Dir → ℝ) (i i' : Dir) :
    (Kern.pull σ K).symbolK k i i' =
      ((YMFlow.Lib.LatticeSym.sg σ (0, i) * YMFlow.Lib.LatticeSym.sg σ (0, i') : ℝ) : ℂ) * ewave (YMFlow.Lib.LatticeSym.ap σ k) (YMFlow.Lib.Resolvent.fl σ (σ.1 i') - YMFlow.Lib.Resolvent.fl σ (σ.1 i)) *
        K.symbolK (YMFlow.Lib.LatticeSym.ap σ k) (σ.1 i) (σ.1 i') := by
  set c : Pt ℤ := YMFlow.Lib.Resolvent.fl σ (σ.1 i) - YMFlow.Lib.Resolvent.fl σ (σ.1 i') with hc
  unfold Kern.symbolK
  simp only [Matrix.of_apply, exp_I_sum_eq_ewave]
  rw [← (apShift σ c).tsum_eq (fun z => ((Kern.pull σ K (0, i) (z, i') : ℝ) : ℂ) * ewave k z)]
  have hsg : ∀ z : Pt ℤ, YMFlow.Lib.LatticeSym.sg σ (z, i') = YMFlow.Lib.LatticeSym.sg σ (0, i') := fun z => by rw [YMFlow.Lib.LatticeSym.sg_def, YMFlow.Lib.LatticeSym.sg_def]
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [kernel_pull_term σ K hK i i']
  simp only [apShift, Equiv.coe_fn_mk, YMFlow.Lib.LatticeSym.ap_inv_ap]
  rw [show w - c + (YMFlow.Lib.Resolvent.fl σ (σ.1 i) - YMFlow.Lib.Resolvent.fl σ (σ.1 i')) = w from by rw [hc]; abel]
  simp only [hsg, ewave_ap]
  have : ewave (YMFlow.Lib.LatticeSym.ap σ k) (w - c) = ewave (YMFlow.Lib.LatticeSym.ap σ k) w * ewave (YMFlow.Lib.LatticeSym.ap σ k) (YMFlow.Lib.Resolvent.fl σ (σ.1 i') - YMFlow.Lib.Resolvent.fl σ (σ.1 i)) := by
    rw [← ewave_add]
    congr 1
    rw [hc]; abel
  rw [this]
  push_cast
  ring

theorem summable_pull_row (σ : PointSym) (K : Kern) (hK : K.TransInv)
    (hrow : ∀ i i' : Dir, Summable fun z : Pt ℤ => |K (0, i) (z, i')|) (i i' : Dir) :
    Summable fun z : Pt ℤ => |Kern.pull σ K (0, i) (z, i')| := by
  have h := (Equiv.summable_iff (apShift σ (YMFlow.Lib.Resolvent.fl σ (σ.1 i) - YMFlow.Lib.Resolvent.fl σ (σ.1 i'))).symm).2
    (hrow (σ.1 i) (σ.1 i'))
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) h
  rw [kernel_pull_term σ K hK, abs_mul, abs_mul]
  have h1 : |YMFlow.Lib.LatticeSym.sg σ (0, i)| = 1 := YMFlow.Lib.LatticeSym.sg_abs σ _
  have h2 : |YMFlow.Lib.LatticeSym.sg σ (z, i')| = 1 := YMFlow.Lib.LatticeSym.sg_abs σ _
  rw [h1, h2, one_mul, one_mul]
  rfl

theorem summable_pull_symb (σ : PointSym) (K : Kern) (hK : K.TransInv)
    (hrow : ∀ i i' : Dir, Summable fun z : Pt ℤ => |K (0, i) (z, i')|) (k : Dir → ℝ) (i i' : Dir) :
    Summable fun z : Pt ℤ => ((Kern.pull σ K (0, i) (z, i') : ℝ) : ℂ) * ewave k z := by
  refine Summable.of_norm ?_
  refine (summable_pull_row σ K hK hrow i i').congr fun z => ?_
  rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem symbolK_pointAvg (K : Kern) (hK : K.TransInv)
    (hrow : ∀ i i' : Dir, Summable fun z : Pt ℤ => |K (0, i) (z, i')|) (k : Dir → ℝ) (i i' : Dir) :
    (Kern.pointAvg K).symbolK k i i' =
      (Fintype.card PointSym : ℂ)⁻¹ * ∑ σ : PointSym, (Kern.pull σ K).symbolK k i i' := by
  unfold Kern.symbolK
  simp only [Matrix.of_apply, exp_I_sum_eq_ewave]
  have h : ∀ z : Pt ℤ, ((Kern.pointAvg K (0, i) (z, i') : ℝ) : ℂ) * ewave k z =
      (Fintype.card PointSym : ℂ)⁻¹ * ∑ σ : PointSym,
        ((Kern.pull σ K (0, i) (z, i') : ℝ) : ℂ) * ewave k z := by
    intro z
    simp only [Kern.pointAvg]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [tsum_congr h, tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => summable_pull_symb σ K hK hrow k i i')]

theorem norm_pull_diff (σ : PointSym) (K : Kern) (hK : K.TransInv)
    (h0 : ∀ k, curlKern.symbolK k = symbolK0 k) (C : ℝ)
    (hb : ∀ k, mnorm (K.symbolK k - symbolK0 k) ≤ C * ‖k‖ ^ 3) (k : Dir → ℝ) (i i' : Dir) :
    ‖(Kern.pull σ K).symbolK k i i' - symbolK0 k i i'‖ ≤ C * ‖k‖ ^ 3 := by
  have h1 : symbolK0 k i i' = (Kern.pull σ curlKern).symbolK k i i' := by
    rw [YMFlow.Lib.Resolvent.curlKern_symInv, h0]
  rw [h1, symbolK_pull σ K hK, symbolK_pull σ curlKern curlKern_transInv, ← mul_sub, norm_mul]
  have hn : ‖((YMFlow.Lib.LatticeSym.sg σ (0, i) * YMFlow.Lib.LatticeSym.sg σ (0, i') : ℝ) : ℂ) * ewave (YMFlow.Lib.LatticeSym.ap σ k) (YMFlow.Lib.Resolvent.fl σ (σ.1 i') - YMFlow.Lib.Resolvent.fl σ (σ.1 i))‖ = 1 := by
    rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, YMFlow.Lib.LatticeSym.sg_abs, YMFlow.Lib.LatticeSym.sg_abs, mul_one]
  rw [hn, one_mul, h0]
  refine (YMFlow.Lib.Misc.norm_entry_le_mnorm (K.symbolK (YMFlow.Lib.LatticeSym.ap σ k) - symbolK0 (YMFlow.Lib.LatticeSym.ap σ k)) (σ.1 i) (σ.1 i')).trans ?_
  have := hb (YMFlow.Lib.LatticeSym.ap σ k)
  rwa [YMFlow.Lib.Misc.norm_ap] at this

theorem symbol_bound_pointAvg (K : Kern) (hK : K.TransInv)
    (hrow : ∀ i i' : Dir, Summable fun z : Pt ℤ => |K (0, i) (z, i')|)
    (h0 : ∀ k, curlKern.symbolK k = symbolK0 k) (C : ℝ)
    (hb : ∀ k, mnorm (K.symbolK k - symbolK0 k) ≤ C * ‖k‖ ^ 3) (k : Dir → ℝ) :
    mnorm ((Kern.pointAvg K).symbolK k - symbolK0 k) ≤ C * ‖k‖ ^ 3 := by
  have hD : 0 ≤ C * ‖k‖ ^ 3 := (norm_nonneg (fun i j => (K.symbolK k - symbolK0 k) i j : Dir → Dir → ℂ)).trans (hb k)
  refine YMFlow.Lib.Misc.mnorm_le hD fun i i' => ?_
  have h384 : (Fintype.card PointSym : ℂ) ≠ 0 := by rw [card_pointSym]; norm_num
  have hr : ∀ M : ℂ, M = (Fintype.card PointSym : ℂ)⁻¹ * ∑ σ : PointSym, M := by
    intro M
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  simp only [Matrix.sub_apply]
  rw [symbolK_pointAvg K hK hrow, hr (symbolK0 k i i'), ← mul_sub, ← Finset.sum_sub_distrib,
    norm_mul]
  have hc : ‖(Fintype.card PointSym : ℂ)⁻¹‖ = (Fintype.card PointSym : ℝ)⁻¹ := by
    rw [norm_inv]; simp
  rw [hc]
  calc (Fintype.card PointSym : ℝ)⁻¹ *
        ‖∑ σ : PointSym, ((Kern.pull σ K).symbolK k i i' - symbolK0 k i i')‖
      ≤ (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym, C * ‖k‖ ^ 3 := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact norm_pull_diff σ K hK h0 C hb k i i'
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pointSym]
        norm_num
        ring

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem shift_eq_iff (x : Pt ℤ) (e ch : Link ℤ) :
    ((e.1 + x, e.2) = ch) ↔ (e = (ch.1 - x, ch.2)) := by
  rw [Prod.ext_iff, Prod.ext_iff]
  simp only [eq_sub_iff_add_eq]

theorem mem_shiftLinks (x : Pt ℤ) (X : Finset (Link ℤ)) (e : Link ℤ) :
    e ∈ shiftLinks x X ↔ (e.1 - x, e.2) ∈ X := by
  unfold shiftLinks
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf
  · intro h
    exact ⟨_, h, by simp⟩

/-- The linear map `b ↦ (b_{e + x})_{e ∈ X}`. -/
def readZ (N : ℕ) (x : Pt ℤ) (X : Finset (Link ℤ)) : (shiftLinks x X → Lie N) →L[ℝ] (X → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b e => b ⟨(e.1.1 + x, e.1.2), (mem_shiftLinks x X _).2 (by simp)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem readZ_apply (x : Pt ℤ) (X : Finset (Link ℤ)) (b : shiftLinks x X → Lie N) (e : X) :
    readZ N x X b e = b ⟨(e.1.1 + x, e.1.2), (mem_shiftLinks x X _).2 (by simp)⟩ := rfl

theorem chart_shift (G : Field ℤ (SU N) → ℝ) (x : Pt ℤ) (X : Finset (Link ℤ))
    (hdep : DependsOn G (X : Set (Link ℤ))) (V : Field ℤ (SU N)) :
    chart (fun V => G (translate x V)) (shiftLinks x X) V =
      chart G X (translate x V) ∘ readZ N x X := by
  funext b
  unfold chart
  apply hdep
  intro e he
  have he' : e ∈ X := he
  have hm : (e.1 + x, e.2) ∈ shiftLinks x X := (mem_shiftLinks x X _).2 (by simpa using he')
  simp only [translate, expMul, extendZero, dif_pos he', dif_pos hm]
  rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix

theorem mnorm_nonneg (M : Matrix Dir Dir ℂ) : 0 ≤ mnorm M := norm_nonneg _

theorem piOf_mulVec_self (h : Dir → ℂ) : piOf h *ᵥ h = 0 := by
  by_cases hh : h = 0
  · simp [hh]
  · unfold piOf
    rw [sub_mulVec, one_mulVec, projOf_mulVec_self hh, sub_self]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

variable {N : ℕ} {ε : ℝ}

theorem extendZero_smul_Taylor (K : Construction N ε) (t : ℝ) (c : YMFlow.Lib.Taylor.Cc K) :
    extendZero (YMFlow.Lib.Taylor.XB K) (t • c) = t • extendZero (YMFlow.Lib.Taylor.XB K) c := by
  funext e
  by_cases hg : e ∈ YMFlow.Lib.Taylor.XB K
  · simp [YMFlow.Lib.Taylor.extendZero_mem _ hg]
  · simp [extendZero, hg]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory Complex
open YMFlow

/-- The trigonometric series with the coefficients `c`. -/
def tser (c : Pt ℤ → ℂ) (k : Dir → ℝ) : ℂ := ∑' y, c y * ewave k y

theorem tser_apply (c : Pt ℤ → ℂ) (k : Dir → ℝ) : tser c k = ∑' y, c y * ewave k y := rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

/-- The value of a multilinear form at the unit vectors of `ℝ^k` is at most its norm. -/
theorem abs_units_le {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => (Fin k → ℝ)) ℝ) :
    |M (fun i => Pi.single i 1)| ≤ ‖M‖ := by
  have h1 : ∀ i : Fin k, ‖(Pi.single i (1 : ℝ) : Fin k → ℝ)‖ ≤ 1 := fun i => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
    by_cases h : l = i
    · subst h; simp
    · simp [h]
  calc |M (fun i => Pi.single i 1)| = ‖M (fun i => Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖M‖ * ∏ i, ‖(Pi.single i (1 : ℝ) : Fin k → ℝ)‖ := M.le_opNorm _
    _ ≤ ‖M‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => h1 i
    _ = ‖M‖ := mul_one _

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

theorem expSU_add_smul (B : Lie N) (s δ : ℝ) :
    expSU ((s + δ) • B) = expSU (δ • B) * expSU (s • B) := by
  apply Subtype.ext
  change NormedSpace.exp (((s + δ) • B : Lie N).mat) =
    NormedSpace.exp ((δ • B : Lie N).mat) * NormedSpace.exp ((s • B : Lie N).mat)
  have h1 : ((s + δ) • B : Lie N).mat = (δ • B : Lie N).mat + (s • B : Lie N).mat := by
    have : (s + δ) • B = δ • B + s • B := by rw [add_smul, add_comm]
    rw [this]
    rfl
  rw [h1]
  have hcomm : Commute (δ • B.mat) (s • B.mat) :=
    ((Commute.refl B.mat).smul_left δ).smul_right s
  exact Matrix.exp_add_of_commute _ _ hcomm

theorem extendZero_smul {R : Type} [CommRing R] [DecidableEq R] (X : Finset (Link R)) (c : ℝ)
    (b : X → Lie N) : extendZero X (c • b) = c • extendZero X b := by
  funext e
  by_cases he : e ∈ X
  · simp [extendZero, he]
  · simp [extendZero, he]

theorem expMul_add_smul {R : Type} [CommRing R] [DecidableEq R] (X : Finset (Link R))
    (b : X → Lie N) (s δ : ℝ) :
    expMul (extendZero X ((s + δ) • b)) (1 : Field R (SU N)) =
      expMul (extendZero X (δ • b)) (expMul (extendZero X (s • b)) 1) := by
  funext e
  simp only [expMul, extendZero_smul, Pi.smul_apply, Pi.one_apply, mul_one]
  rw [expSU_add_smul]

theorem lip_summand (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn (a X) (X : Set (Link ℤ))) (hCk : IsCk 1 (a X) X) (x : Pt (Torus L))
    (hne : cNorm (a X) X 1 ≠ ⊤) (b : TV L N) :
    ‖chart (summand a L x X) Finset.univ 1 b - chart (summand a L x X) Finset.univ 1 0‖ ≤
      (cNorm (a X) X 1).toReal * ‖b‖ := by
  set T := chart (summand a L x X) Finset.univ 1 with hT
  set C := (cNorm (a X) X 1).toReal with hC
  let g : ℝ → ℝ := fun s => T (s • b)
  let U : ℝ → Field (Torus L) (SU N) := fun s => expMul (extendZero Finset.univ (s • b)) 1
  have hder : ∀ s : ℝ, HasDerivAt g
      (fderiv ℝ (chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (U s))) 0 (Psi L x X b)) s := by
    intro s
    set V := YMFlow.Lib.SUChart.W_DerivNorm L x (U s) with hV
    set φ := chart (a X) X V with hφ
    have hφd : DifferentiableAt ℝ φ 0 := (hCk V).differentiableAt one_ne_zero
    have hU : chart (summand a L x X) Finset.univ (U s) = φ ∘ Psi L x X := chart_summand a X hdep x _
    have h1 : HasFDerivAt (chart (summand a L x X) Finset.univ (U s))
        ((fderiv ℝ φ 0).comp (Psi L x X)) 0 := by
      rw [hU]
      have h0 : HasFDerivAt φ (fderiv ℝ φ 0) (Psi L x X 0) := by
        rw [map_zero]; exact hφd.hasFDerivAt
      exact h0.comp 0 (Psi L x X).hasFDerivAt
    have d1 : HasDerivAt (fun δ : ℝ => δ • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    have d2 := h1.comp_hasDerivAt_of_eq (0 : ℝ) d1 (by simp)
    have d3 : (chart (summand a L x X) Finset.univ (U s) ∘ fun δ : ℝ => δ • b) =
        fun δ => g (s + δ) := by
      funext δ
      simp only [Function.comp_apply, chart, g, hT, U]
      rw [expMul_add_smul]
    rw [d3] at d2
    have d2' : HasDerivAt (fun δ => g (s + δ)) ((fderiv ℝ φ 0).comp (Psi L x X) b) (s - s) := by
      rw [sub_self]; exact d2
    have d4 := d2'.comp_sub_const s s
    simp only [add_sub_cancel] at d4
    exact d4
  have hbound : ∀ s ∈ (Set.univ : Set ℝ),
      ‖fderiv ℝ (chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (U s))) 0 (Psi L x X b)‖ ≤ C * ‖b‖ := by
    intro s _
    have h1 : ‖fderiv ℝ (chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (U s))) 0‖ ≤ C := by
      have := YMFlow.Lib.SUChart.norm_derivX_le_toReal (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (U s)) (le_refl 1) hne
      rwa [derivX, norm_iteratedFDeriv_one] at this
    calc _ ≤ ‖fderiv ℝ (chart (a X) X (YMFlow.Lib.SUChart.W_DerivNorm L x (U s))) 0‖ * ‖Psi L x X b‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖b‖ := mul_le_mul h1 (norm_Psi_le x X b) (norm_nonneg _)
            (le_trans (ContinuousLinearMap.opNorm_nonneg _) h1)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Set.univ)
    (x := 0) (y := 1) (fun s _ => (hder s).hasDerivWithinAt) hbound convex_univ trivial trivial
  simpa [g] using this

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

/-- `Re x* M x`. -/
def qf (M : Matrix Dir Dir ℂ) (x : Dir → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

/-- `|x|²`. -/
def nsq (x : Dir → ℂ) : ℝ := (star x ⬝ᵥ x).re

theorem nsq_nonneg (x : Dir → ℂ) : 0 ≤ nsq x :=
  (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg x)).1

theorem dot_self_real' (w : Dir → ℂ) : star w ⬝ᵥ w = ((nsq w : ℝ) : ℂ) := by
  have := (Matrix.isHermitian_one (n := Dir) (α := ℂ)).im_star_dotProduct_mulVec_self w
  simp only [one_mulVec] at this
  exact Complex.ext (by simp [nsq]) (by rw [Complex.ofReal_im]; exact this)

theorem qf_one (x : Dir → ℂ) : qf 1 x = nsq x := by simp [qf, nsq]

theorem qf_add (A B : Matrix Dir Dir ℂ) (x : Dir → ℂ) : qf (A + B) x = qf A x + qf B x := by
  simp [qf, add_mulVec, dotProduct_add]

theorem qf_sub (A B : Matrix Dir Dir ℂ) (x : Dir → ℂ) : qf (A - B) x = qf A x - qf B x := by
  simp [qf, sub_mulVec, dotProduct_sub]

theorem qf_smul (c : ℝ) (A : Matrix Dir Dir ℂ) (x : Dir → ℂ) :
    qf ((c : ℂ) • A) x = c * qf A x := by
  simp [qf, smul_mulVec, dotProduct_smul]

theorem qf_sum {ι : Type} (s : Finset ι) (M : ι → Matrix Dir Dir ℂ) (x : Dir → ℂ) :
    qf (∑ z ∈ s, M z) x = ∑ z ∈ s, qf (M z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qf]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qf_add, ih]

theorem qf_le_of_le {A B : Matrix Dir Dir ℂ} (h : A ≤ B) (x : Dir → ℂ) : qf A x ≤ qf B x := by
  have h1 := (Complex.nonneg_iff.1 ((Matrix.le_iff.1 h).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at h1
  unfold qf; linarith

theorem qf_nonneg {A : Matrix Dir Dir ℂ} (h : 0 ≤ A) (x : Dir → ℂ) : 0 ≤ qf A x := by
  have := qf_le_of_le h x
  simpa [qf] using this

theorem qf_congr (B A : Matrix Dir Dir ℂ) (x : Dir → ℂ) :
    qf A (B *ᵥ x) = qf (Bᴴ * A * B) x := by
  simp only [qf, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← mulVec_mulVec]

theorem qf_conj (T A : Matrix Dir Dir ℂ) (x : Dir → ℂ) : qf (T * A * Tᴴ) x = qf A (Tᴴ *ᵥ x) := by
  rw [qf_congr, conjTranspose_conjTranspose]

theorem qf_piOf (h x : Dir → ℂ) : qf (piOf h) x = nsq (piOf h *ᵥ x) := by
  have := qf_congr (piOf h) 1 x
  rw [qf_one, YMFlow.Lib.Misc.piOf_herm, Matrix.mul_one, YMFlow.Lib.Misc.piOf_idem] at this
  exact this.symm

theorem nsq_piOf_le (h x : Dir → ℂ) : nsq (piOf h *ᵥ x) ≤ nsq x := by
  have h1 : qf (projOf h) x = nsq (projOf h *ᵥ x) := by
    have := qf_congr (projOf h) 1 x
    rw [qf_one, YMFlow.Lib.Misc.projOf_herm, Matrix.mul_one, YMFlow.Lib.Misc.projOf_idem] at this
    exact this.symm
  have h2 : qf (piOf h) x + qf (projOf h) x = nsq x := by
    rw [← qf_add, piOf, sub_add_cancel, qf_one]
  rw [← qf_piOf]
  linarith [nsq_nonneg (projOf h *ᵥ x)]

theorem re_dot_sq_le (w u : Dir → ℂ) : (star w ⬝ᵥ u).re ^ 2 ≤ nsq w * nsq u := by
  have h := YMFlow.Lib.Misc.psd_cs Matrix.PosSemidef.one w u
  simp only [one_mulVec] at h
  refine le_trans ?_ h
  have := Complex.abs_re_le_norm (star w ⬝ᵥ u)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- `|Mx|² ≤ λ x*Mx` for `0 ≤ M ≤ λ`. -/
theorem nsq_mulVec_le {M : Matrix Dir Dir ℂ} (hM : M.PosSemidef) {lam : ℝ}
    (hl : ∀ y, qf M y ≤ lam * nsq y) (x : Dir → ℂ) : nsq (M *ᵥ x) ≤ lam * qf M x := by
  have h := YMFlow.Lib.Misc.psd_cs hM (M *ᵥ x) x
  have e1 : star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ((nsq (M *ᵥ x) : ℝ) : ℂ) := dot_self_real' _
  rw [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have h2 := hl (M *ᵥ x)
  have hq : 0 ≤ qf M x := (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg x)).1
  have hn := nsq_nonneg (M *ᵥ x)
  have h3 : nsq (M *ᵥ x) ^ 2 ≤ lam * nsq (M *ᵥ x) * qf M x := by
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right h2 hq
  by_cases h0 : nsq (M *ᵥ x) = 0
  · rw [h0]
    have hlam : 0 ≤ lam ∨ qf M x = 0 := by
      by_cases hq0 : qf M x = 0
      · exact Or.inr hq0
      · left
        have := hl x
        have hx := nsq_nonneg x
        by_contra hneg
        push Not at hneg
        nlinarith [lt_of_le_of_ne hq (Ne.symm hq0)]
    rcases hlam with hl0 | hq0
    · exact mul_nonneg hl0 hq
    · rw [hq0, mul_zero]
  · have hpos : 0 < nsq (M *ᵥ x) := lt_of_le_of_ne hn (Ne.symm h0)
    nlinarith

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem tjz_isDiag (b r j : ℕ) (z : Pt ℤ) (k : Dir → ℂ) : (tjz b r j z k).IsDiag :=
  isDiag_diagonal _

theorem isDiag_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix Dir Dir ℂ) (h : ∀ i ∈ s, (f i).IsDiag) :
    (∑ i ∈ s, f i).IsDiag := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ghat_isDiag (b r m : ℕ) (k : Dir → ℝ) : (Ghat b r m (realK k)).IsDiag := by
  unfold Ghat
  refine (isDiag_sum _ _ fun j _ => isDiag_sum _ _ fun z _ => tjz_isDiag _ _ _ _ _).add ?_
  exact isDiag_sum _ _ fun z _ => (tjz_isDiag _ _ _ _ _).smul _

theorem diag_mul_comm {A Y B : Matrix Dir Dir ℂ} (hA : A.IsDiag) (hY : Y.IsDiag) (hB : B.IsDiag) :
    A * Y * B = A * B * Y := by
  rw [← hA.diagonal_diag, ← hY.diagonal_diag, ← hB.diagonal_diag]
  simp only [diagonal_mul_diagonal]
  congr 1
  funext i
  ring

theorem that_isDiag (b r j : ℕ) (k : Dir → ℂ) : (That b r j k).IsDiag := isDiag_diagonal _

/-- (e.conj) for a diagonal symbol: `Σ_z t_{j,z}(k) Y(k_z)`. -/
theorem conjSymbol_diag {b : ℕ} (hb : Odd b) (r j : ℕ) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hY : ∀ u, (Y u).IsDiag) (k : Dir → ℝ) :
    conjSymbol b r j Y k = ∑ z ∈ centredCube (b ^ j), tjz b r j z (realK k) * Y (fineMom b j k z) := by
  unfold conjSymbol
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [diag_mul_comm (that_isDiag _ _ _ _) (hY _) (that_isDiag _ _ _ _).conjTranspose,
    ← conj_term hb r j k z, smul_mul_assoc]

/-- `Ĝ_m` as a sum of conjugated symbols. -/
theorem ghat_eq_conj {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℝ) :
    Ghat b r m (realK k) = (∑ j ∈ Finset.range m, conjSymbol b r j (fun _ => 1) k) +
      conjSymbol b r m (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k := by
  unfold Ghat
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjSymbol_diag hb r j _ (fun _ => isDiag_one) k]
    exact Finset.sum_congr rfl fun z _ => by rw [Matrix.mul_one]
  · rw [conjSymbol_diag hb r m _ (fun u => (isDiag_one).smul _) k]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [dz_eq, Matrix.mul_smul, Matrix.mul_one]

theorem conj_one_nonneg (b r j : ℕ) (k : Dir → ℝ) : 0 ≤ conjSymbol b r j (fun _ => 1) k := by
  unfold conjSymbol
  refine smul_nonneg (pow_nonneg (inv_nonneg.2 (by unfold ellC; exact Nat.cast_nonneg _)) _) ?_
  refine Finset.sum_nonneg fun z _ => ?_
  rw [Matrix.mul_one]
  exact Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_self_mul_conjTranspose _)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory Matrix
open scoped ComplexConjugate
open YMFlow

instance  instIsFiniteMeasureForallDirRealFourierMeasure : IsFiniteMeasure fourierMeasure := by
  haveI : IsFiniteMeasure (volume.restrict kbox) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  unfold fourierMeasure
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem derivForm_shift (a : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn a (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) a X) (x : Pt ℤ)
    {l : ℕ} (ch : Fin l → Link ℤ) :
    derivForm (fun U => a (translate x U)) (shiftLinks x X) l ch =
      derivForm a X l (fun i => ((ch i).1 - x, (ch i).2)) := by
  unfold derivForm
  by_cases h : ∀ i, ch i ∈ shiftLinks x X
  · have h' : ∀ i, ((ch i).1 - x, (ch i).2) ∈ X := fun i => (mem_shiftLinks x X _).1 (h i)
    rw [dif_pos h, dif_pos h']
    have hF : ContDiffAt ℝ l (chart a X 1) (readZ N x X 0) := by
      rw [map_zero]; exact (hCk 1).of_le (by exact_mod_cast le_top)
    have e1 : derivX (fun U => a (translate x U)) (shiftLinks x X) 1 l =
        iteratedFDeriv ℝ l (chart a X 1 ∘ readZ N x X) 0 := by
      unfold derivX
      rw [chart_shift a x X hdep]
      rfl
    ext m
    rw [e1, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (readZ N x X) hF le_rfl]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
    unfold derivX
    congr 1
    funext i
    funext e
    simp only [ContinuousLinearMap.single_apply, readZ_apply, Pi.single_apply, Subtype.ext_iff,
      shift_eq_iff]
  · have h' : ¬ ∀ i, ((ch i).1 - x, (ch i).2) ∈ X := fun hh => h fun i => (mem_shiftLinks x X _).2 (hh i)
    rw [dif_neg h, dif_neg h']

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal
open YMFlow
variable {N : ℕ}

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
variable {N : ℕ}

theorem torus_hasFDerivAt (hC : _root_.YMFlow.Commutant.Stmt N)
    (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (hdep : ∀ X, DependsOn (a X) (X : Set (Link ℤ))) (hCk : ∀ X, IsCk 1 (a X) X)
    (hg : ∀ X, GaugeInv (a X)) (hsum : (∑' X : Finset (Link ℤ), cNorm (a X) X 1) ≠ ⊤) (L : ℕ+) :
    HasFDerivAt (chart (torusSum a (L := L)) Finset.univ 1)
      (0 : (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) →L[ℝ] ℝ) 0 := by
  have hne : ∀ X, cNorm (a X) X 1 ≠ ⊤ := fun X => ENNReal.ne_top_of_tsum_ne_top hsum X
  have hu : Summable fun X : Finset (Link ℤ) => (cNorm (a X) X 1).toReal :=
    ENNReal.summable_toReal hsum
  have hx : ∀ x : Pt (Torus L), HasFDerivAt
      (fun b => ∑' X : Finset (Link ℤ), chart (summand a L x X) Finset.univ 1 b)
      (0 : TV L N →L[ℝ] ℝ) 0 := by
    intro x
    refine hasFDerivAt_tsum_zero (fun X b => chart (summand a L x X) Finset.univ 1 b)
      (fun X => (cNorm (a X) X 1).toReal) hu (fun X => ENNReal.toReal_nonneg)
      (fun X b => lip_summand a X (hdep X) (hCk X) x (hne X) b)
      (fun X => hasFDerivAt_summand hC a X (hdep X) (hCk X) (hg X) x) ?_
    intro b
    refine Summable.of_norm_bounded hu fun X => ?_
    rw [Real.norm_eq_abs]
    exact abs_summand_le a X x _ (hne X)
  have hs := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Pt (Torus L)))) (fun x _ => hx x)
  simp only [Finset.sum_const_zero] at hs
  exact hs

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem ghat_zero (b r : ℕ) (k : Dir → ℝ) :
    Ghat b r 0 (realK k) = ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ) := by
  unfold Ghat
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, centredCube_one,
    Finset.sum_singleton, tjz_zero_zero]
  rw [dz_eq]
  have : fineMom b 0 k 0 = k := by funext α; simp [fineMom]
  rw [this]

end YMFlow.Lib.Torus
