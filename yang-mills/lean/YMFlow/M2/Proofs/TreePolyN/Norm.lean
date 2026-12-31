module

public import YMFlow.M2.Proofs.TreePolyN.Kernel
public import YMFlow.M2.Statements.Heat
public import Mathlib.Analysis.Complex.Exponential
import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor23

/-!
# TreePolyN: the norm of `(P∘𝒲)_k` (12:81-85)

`KS ν Q m = Σ_s exp(ν max|e_i|) |Q_m(s)|` is the coefficient sum of the kernels; by x.normequiv
(`PartSum`) it bounds `‖Q‖°_ν` and is bounded by `D^m ‖Q‖°_ν` (`wnorm_le_KS`, `KS_le`). The kernels of
`(P∘𝒲)_k` are symmetrised sums of `Σ_y P(y) Θ_{y,k}`, whose letters lie within distance `max|y| + 1`
and whose sizes grow polynomially in `max|y|` (`Th_N1_le`); hence `compWPoly_norm`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset
open scoped ENNReal Matrix.Norms.Frobenius

variable {N : ℕ}

/-- The weighted coefficient sum of the kernel of degree `m`. -/
def KS (ν : ℝ) (Q : ZPoly N) (m : ℕ) : ℝ≥0∞ :=
  ∑' s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (ν * rad s)) * ‖Q m s‖ₑ

theorem KS_eq (ν : ℝ) (Q : ZPoly N) (m : ℕ) :
    KS ν Q m = ∑' es : Fin m → Link ℤ, ∑ α : Fin m → LieIdx N,
      ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * ‖CKern.toForm (Q m) es (fun i => lieBasis N (α i))‖ₑ := by
  rw [KS, ← (Lib.Taylor.slotEquiv m).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun es => ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Lib.Misc.toForm_basis]
  rfl

theorem wnorm_le_KS (hPS : M2.NormEquiv.PartSum N) (ν : ℝ) (Q : ZPoly N) :
    ZPoly.wnorm ν Q ≤ ∑' m, KS ν Q m := by
  unfold ZPoly.wnorm
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [KS_eq]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [← Finset.mul_sum]
  gcongr
  have := (hPS m (CKern.toForm (Q m) es)).1
  simpa only [enorm_eq_nnnorm] using this

theorem KS_le (hPS : M2.NormEquiv.PartSum N) (ν : ℝ) (Q : ZPoly N) (m : ℕ) :
    KS ν Q m ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) ^ m * ZPoly.wnorm ν Q := by
  rw [KS_eq]
  calc ∑' es : Fin m → Link ℤ, ∑ α : Fin m → LieIdx N, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
        ‖CKern.toForm (Q m) es (fun i => lieBasis N (α i))‖ₑ
      ≤ ∑' es : Fin m → Link ℤ, (Fintype.card (LieIdx N) : ℝ≥0∞) ^ m *
          (ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (Q m) es‖₊ : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [← Finset.mul_sum, mul_left_comm]
        gcongr
        have := (hPS m (CKern.toForm (Q m) es)).2
        simpa only [enorm_eq_nnnorm] using this
    _ = (Fintype.card (LieIdx N) : ℝ≥0∞) ^ m * ∑' es : Fin m → Link ℤ,
          ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (Q m) es‖₊ : ℝ≥0∞) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := by
        gcongr
        exact ENNReal.le_tsum (f := fun m => ∑' es : Fin m → Link ℤ,
          ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (Q m) es‖₊ : ℝ≥0∞)) m

/-! ## Polynomial factors against exponentials -/

/-- The constant of `(8r + 9)^n ≤ C exp(νr)`. -/
def pexp (ν : ℝ) (n : ℕ) : ℝ := (8 / ν) ^ n * n.factorial * Real.exp (9 * ν / 8)

theorem pexp_nonneg {ν : ℝ} (hν : 0 < ν) (n : ℕ) : 0 ≤ pexp ν n := by
  unfold pexp
  have := Real.exp_pos (9 * ν / 8)
  positivity

theorem poly_le_exp {ν : ℝ} (hν : 0 < ν) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (8 * r + 9) ^ n ≤ pexp ν n * Real.exp (ν * r) := by
  have hx : 0 ≤ ν * r + 9 * ν / 8 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h1
  have e1 : 8 * r + 9 = (8 / ν) * (ν * r + 9 * ν / 8) := by field_simp
  rw [e1, mul_pow, pexp, Real.exp_add] at *
  calc (8 / ν) ^ n * (ν * r + 9 * ν / 8) ^ n
      ≤ (8 / ν) ^ n * (Real.exp (ν * r) * Real.exp (9 * ν / 8) * n.factorial) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (8 / ν) ^ n * n.factorial * Real.exp (9 * ν / 8) * Real.exp (ν * r) := by ring

theorem enorm_ofReal_mul (a x : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal a * ‖x‖ₑ = ENNReal.ofReal (a * |x|) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul ha]

/-- Finite weighted norms give polynomial growth of the coefficients. -/
theorem growth_of_wnorm (hPS : M2.NormEquiv.PartSum N) {ν : ℝ} (hν : 0 < ν) {P : ZPoly N}
    (hP : ZPoly.wnorm ν P ≠ ⊤) : Growth P := by
  intro l n
  have hKS : KS ν P l ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hP) (KS_le hPS ν P l)
  have hs : Summable fun y : Fin l → Lib.Taylor.Slot N => Real.exp (ν * rad y) * |P l y| := by
    rw [KS] at hKS
    simp only [enorm_ofReal_mul _ _ (Real.exp_pos _).le] at hKS
    have := ENNReal.summable_toReal hKS
    refine this.congr fun y => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (by positivity))
    (fun y => ?_) (hs.mul_left (pexp ν n))
  have := poly_le_exp hν n (Nat.cast_nonneg (rad y))
  calc |P l y| * (8 * (rad y : ℝ) + 9) ^ n ≤ |P l y| * (pexp ν n * Real.exp (ν * rad y)) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = pexp ν n * (Real.exp (ν * rad y) * |P l y|) := by ring

/-! ## The coefficients of `(P∘𝒲)_k` near the links of `y` -/

theorem rad_le_of_lett {l m : ℕ} (y : Fin l → Lib.Taylor.Slot N) (k : ℕ) (s : Fin m → Lib.Taylor.Slot N)
    (hs : word s ∈ (Th y k).coeff.support) : rad s ≤ rad y + 1 := by
  show tupleRadius (fun i => (s i).1) ≤ rad y + 1
  unfold tupleRadius
  refine Finset.sup_le fun j _ => ?_
  have hmem : s j ∈ (word s).toList := by
    rw [word, FreeMonoid.toList_ofList]
    exact List.mem_ofFn.2 ⟨j, rfl⟩
  obtain ⟨i, a, ha, hx⟩ := Th_lett y k _ hs _ hmem
  have hb := (loopL_near (y i).1.1 (y i).1.2 (rad y) fun b => abs_le_rad y i b).2 a ha
  unfold pdist
  refine Finset.sup_le fun b _ => ?_
  have h1 := hb b
  rw [← hx] at h1
  have h2 : (((s j).1.1 b - (0 : Pt ℤ) b).natAbs : ℤ) ≤ ((rad y + 1 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, Pi.zero_apply, sub_zero]; exact h1
  have h3 : ((s j).1.1 b - (0 : Pt ℤ) b).natAbs ≤ rad y + 1 := by exact_mod_cast h2
  exact h3

/-- The weighted size of `s ↦ Θ_{y,k}(s)`. -/
theorem Th_weighted {l : ℕ} (y : Fin l → Lib.Taylor.Slot N) (k m : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) :
    ∑' s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (μ * rad s)) * ‖(Th y k).coeff (word s)‖ₑ ≤
      ENNReal.ofReal (Real.exp (μ * (rad y + 1)) * (CL N ^ l * lam N (rad y) ^ (k + l))) := by
  classical
  have h1 : ∀ s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (μ * rad s)) * ‖(Th y k).coeff (word s)‖ₑ ≤
      ENNReal.ofReal (Real.exp (μ * (rad y + 1))) * ‖(Th y k).coeff (word s)‖ₑ := by
    intro s
    by_cases hs : word s ∈ (Th y k).coeff.support
    · gcongr
      have := rad_le_of_lett y k s hs
      exact_mod_cast this
    · rw [Finsupp.notMem_support_iff.1 hs]
      simp
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  refine (ENNReal.tsum_comp_le_tsum_of_injective word_injective
    (fun u => ‖(Th y k).coeff u‖ₑ)).trans ?_
  rw [tsum_eq_sum (s := (Th y k).coeff.support) fun u hu => by
    rw [Finsupp.notMem_support_iff.1 hu, enorm_zero]]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (Th_N1_le y k))
  rw [Nw, ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (norm_nonneg _)
    (by rw [wt_one]; exact zero_le_one)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [wt_one, mul_one, ofReal_norm]

/-! ## The norm estimate -/

theorem rad_comp {m : ℕ} (s : Fin m → Lib.Taylor.Slot N) (σ : Equiv.Perm (Fin m)) : rad (s ∘ σ) = rad s := by
  unfold rad tupleRadius
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => pdist (s i).1.1 0) (mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => pdist ((s ∘ σ) i).1.1 0) (mem_univ (σ.symm i))
    simpa using this

/-- Precomposition with a permutation. -/
def permEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) : (Fin m → Lib.Taylor.Slot N) ≃ (Fin m → Lib.Taylor.Slot N) where
  toFun s := s ∘ σ
  invFun s := s ∘ σ.symm
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

/-- The symmetrisation does not increase the weighted coefficient sum. -/
theorem KS_compW_le {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) (hG : Growth P) (k m : ℕ) (μ : ℝ) :
    KS μ (compWPoly P k) m ≤
      ∑' s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (μ * rad s)) * ‖cW P k m s‖ₑ := by
  classical
  have hRep := compW_polyRep hd hG k
  unfold KS
  by_cases hm : m ≤ k + d
  · have e : ∀ s, compWPoly P k m s = (m.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), cW P k m (s ∘ σ) :=
      fun s => by
        show taylorKernelZ (compW P k) m s = _
        rw [Lib.Taylor.tk_kernel hRep, if_pos hm]
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    calc ∑' s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (μ * rad s)) * ‖compWPoly P k m s‖ₑ
        ≤ ∑' s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (m.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m),
            ENNReal.ofReal (Real.exp (μ * rad s)) * ‖cW P k m (s ∘ σ)‖ₑ := by
          refine ENNReal.tsum_le_tsum fun s => ?_
          rw [e, enorm_mul, Real.enorm_eq_ofReal_abs (m.factorial : ℝ)⁻¹,
            abs_of_pos (inv_pos.2 hf), mul_left_comm, ← Finset.mul_sum]
          gcongr
          exact enorm_sum_le _ _
      _ = ENNReal.ofReal (m.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), ∑' s : Fin m → Lib.Taylor.Slot N,
            ENNReal.ofReal (Real.exp (μ * rad s)) * ‖cW P k m (s ∘ σ)‖ₑ := by
          rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      _ = ENNReal.ofReal (m.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin m), ∑' s : Fin m → Lib.Taylor.Slot N,
            ENNReal.ofReal (Real.exp (μ * rad s)) * ‖cW P k m s‖ₑ := by
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          have := (permEquiv σ).tsum_eq
            (fun s => ENNReal.ofReal (Real.exp (μ * rad s)) * ‖cW P k m s‖ₑ)
          rw [← this]
          refine tsum_congr fun s => ?_
          show _ = ENNReal.ofReal (Real.exp (μ * rad (s ∘ σ))) * ‖cW P k m (s ∘ σ)‖ₑ
          rw [rad_comp]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ENNReal.ofReal_inv_of_pos hf, ENNReal.ofReal_natCast,
            ENNReal.inv_mul_cancel (by exact_mod_cast m.factorial_ne_zero) (ENNReal.natCast_ne_top _),
            one_mul]
  · have e : ∀ s, compWPoly P k m s = 0 := fun s => by
      show taylorKernelZ (compW P k) m s = 0
      rw [Lib.Taylor.tk_kernel hRep, if_neg hm]
    simp [e]

/-- The constant of the growth of `Θ` against `exp(ν max|y|)`. -/
def C1 (N : ℕ) (ν : ℝ) (k l : ℕ) : ℝ :=
  Real.exp (ν / 2) * (CL N ^ l * (4 * (K0 N + 1)) ^ (k + l) * pexp (ν / 2) (k + l))

theorem C1_nonneg {ν : ℝ} (hν : 0 < ν) (k l : ℕ) : 0 ≤ C1 N ν k l := by
  unfold C1
  have := pexp_nonneg (half_pos hν) (k + l)
  have := CL_nonneg (N := N)
  have := K0_nonneg (N := N)
  positivity

theorem growth_bound {ν : ℝ} (hν : 0 < ν) (k l r : ℕ) :
    Real.exp (ν / 2 * (r + 1)) * (CL N ^ l * lam N r ^ (k + l)) ≤ C1 N ν k l * Real.exp (ν * r) := by
  have hp := poly_le_exp (half_pos hν) (k + l) (Nat.cast_nonneg (α := ℝ) r)
  have hexp : Real.exp (ν * r) = Real.exp (ν / 2 * r) * Real.exp (ν / 2 * r) := by
    rw [← Real.exp_add]; ring_nf
  have hexp2 : Real.exp (ν / 2 * (r + 1)) = Real.exp (ν / 2) * Real.exp (ν / 2 * r) := by
    rw [← Real.exp_add]; ring_nf
  have hA : 0 ≤ Real.exp (ν / 2) * Real.exp (ν / 2 * r) * CL N ^ l * (4 * (K0 N + 1)) ^ (k + l) := by
    have := CL_nonneg (N := N)
    have := K0_nonneg (N := N)
    positivity
  rw [lam, mul_pow, hexp, hexp2, C1]
  calc Real.exp (ν / 2) * Real.exp (ν / 2 * r) *
        (CL N ^ l * ((4 * (K0 N + 1)) ^ (k + l) * (8 * (r : ℝ) + 9) ^ (k + l)))
      = Real.exp (ν / 2) * Real.exp (ν / 2 * r) * CL N ^ l * (4 * (K0 N + 1)) ^ (k + l) *
          (8 * (r : ℝ) + 9) ^ (k + l) := by ring
    _ ≤ Real.exp (ν / 2) * Real.exp (ν / 2 * r) * CL N ^ l * (4 * (K0 N + 1)) ^ (k + l) *
          (pexp (ν / 2) (k + l) * Real.exp (ν / 2 * r)) := mul_le_mul_of_nonneg_left hp hA
    _ = _ := by ring

/-- The weighted size of the coefficients `cW`. -/
theorem KW_le {ν : ℝ} (hν : 0 < ν) {P : ZPoly N} (k m : ℕ) :
    ∑' s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (ν / 2 * rad s)) * ‖cW P k m s‖ₑ ≤
      ENNReal.ofReal (C1 N ν k (m - k)) * KS ν P (m - k) := by
  by_cases hkm : k ≤ m
  · have e : ∀ s : Fin m → Lib.Taylor.Slot N, cW P k m s = cWl P k (m - k) (word s) := fun s => if_pos hkm
    calc ∑' s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (ν / 2 * rad s)) * ‖cW P k m s‖ₑ
        ≤ ∑' s : Fin m → Lib.Taylor.Slot N, ∑' y : Fin (m - k) → Lib.Taylor.Slot N, ‖P (m - k) y‖ₑ *
            (ENNReal.ofReal (Real.exp (ν / 2 * rad s)) * ‖(Th y k).coeff (word s)‖ₑ) := by
          refine ENNReal.tsum_le_tsum fun s => ?_
          rw [e, cWl]
          refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans (le_of_eq ?_)
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          rw [enorm_mul]
          ring
      _ = ∑' y : Fin (m - k) → Lib.Taylor.Slot N, ‖P (m - k) y‖ₑ * ∑' s : Fin m → Lib.Taylor.Slot N,
            ENNReal.ofReal (Real.exp (ν / 2 * rad s)) * ‖(Th y k).coeff (word s)‖ₑ := by
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun y => ENNReal.tsum_mul_left
      _ ≤ ∑' y : Fin (m - k) → Lib.Taylor.Slot N, ENNReal.ofReal (C1 N ν k (m - k)) *
            (ENNReal.ofReal (Real.exp (ν * rad y)) * ‖P (m - k) y‖ₑ) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          refine (mul_le_mul_right (Th_weighted y k m (ν / 2) (half_pos hν).le) _).trans ?_
          rw [mul_comm ‖P (m - k) y‖ₑ, ← mul_assoc (ENNReal.ofReal (C1 N ν k (m - k))),
            ← ENNReal.ofReal_mul (C1_nonneg hν k _)]
          gcongr ?_ * _
          refine ENNReal.ofReal_le_ofReal ?_
          exact growth_bound (N := N) hν k (m - k) (rad y)
      _ = _ := by rw [ENNReal.tsum_mul_left, KS]
  · have e : ∀ s : Fin m → Lib.Taylor.Slot N, cW P k m s = 0 := fun s => if_neg hkm
    simp [e]

/-- **(i), the norm**: `‖(P∘𝒲)_k‖°_{ν/2} ≤ C ‖P‖°_ν`. -/
theorem compWPoly_norm (hPS : M2.NormEquiv.PartSum N) {ν : ℝ} (hν : 0 < ν) (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ZPoly N, P.DegLE d → ZPoly.wnorm ν P ≠ ⊤ →
      ZPoly.wnorm (ν / 2) (compWPoly P k) ≤ ENNReal.ofReal C * ZPoly.wnorm ν P := by
  classical
  refine ⟨∑ m ∈ range (k + d + 1), C1 N ν k (m - k) * ((Fintype.card (LieIdx N) : ℝ) + 1) ^ d,
    Finset.sum_nonneg fun m _ => mul_nonneg (C1_nonneg hν k _) (by positivity), fun P hd hP => ?_⟩
  have hG := growth_of_wnorm hPS hν hP
  have hRep := compW_polyRep hd hG k
  refine (wnorm_le_KS hPS (ν / 2) (compWPoly P k)).trans ?_
  rw [tsum_eq_sum (s := range (k + d + 1)) fun m hm => ?_]
  · rw [ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (C1_nonneg hν k _) (by positivity),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [mem_range] at hm
    have hD : (Fintype.card (LieIdx N) : ℝ≥0∞) ^ (m - k) ≤
        ((Fintype.card (LieIdx N) : ℝ≥0∞) + 1) ^ d :=
      (pow_le_pow_left₀ zero_le le_self_add _).trans
        (pow_le_pow_right₀ le_add_self (by omega))
    calc KS (ν / 2) (compWPoly P k) m
        ≤ ∑' s : Fin m → Lib.Taylor.Slot N, ENNReal.ofReal (Real.exp (ν / 2 * rad s)) * ‖cW P k m s‖ₑ :=
          KS_compW_le hd hG k m (ν / 2)
      _ ≤ ENNReal.ofReal (C1 N ν k (m - k)) * KS ν P (m - k) := KW_le hν k m
      _ ≤ ENNReal.ofReal (C1 N ν k (m - k)) *
            ((Fintype.card (LieIdx N) : ℝ≥0∞) ^ (m - k) * ZPoly.wnorm ν P) := by
          gcongr
          exact KS_le hPS ν P (m - k)
      _ ≤ ENNReal.ofReal (C1 N ν k (m - k)) *
            (((Fintype.card (LieIdx N) : ℝ≥0∞) + 1) ^ d * ZPoly.wnorm ν P) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (C1_nonneg hν k _), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
            mul_assoc]
  · rw [mem_range, not_lt] at hm
    have e : ∀ s, compWPoly P k m s = 0 := fun s => by
      show taylorKernelZ (compW P k) m s = 0
      rw [Lib.Taylor.tk_kernel hRep, if_neg (by omega)]
    simp [KS, e]

end YMFlow.M2.Proofs.TreePolyN
