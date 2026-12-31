module

public import YMFlow.Paper.Defs.S11
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import YMFlow.Lib.OneStep.OneStep05

/-!
# l.fieldmaxwell: the entry `(2,2)` of the symbol at `k = s e_1`

From `|F̂(k) - πK̂_0(k)| ≤ C|k|³` (`Form.HasMaxwellFull`), with `X = Σ_α c_α u_α`, `Σ c_α² = 1`:
`|Σ_z F((0,2),(z,2))[X,X] cos(s z_1) - π(2 - 2cos s)| ≤ K|s|³` for all real `s`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.FieldMaxwell

open YMFlow

variable {N : ℕ}

/-- The momentum `s e_1`. -/
def ks (s : ℝ) : Dir → ℝ := Pi.single 0 s

private theorem kdot_ks (s : ℝ) (z : Pt ℤ) : kdot (ks s) z = s * (z 0 : ℝ) := by
  simp [kdot, ks, Pi.single_apply]

private theorem re_mul_ewave (a s : ℝ) (z : Pt ℤ) :
    ((a : ℂ) * ewave (ks s) z).re = a * Real.cos (s * (z 0 : ℝ)) := by
  rw [ewave, kdot_ks, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem norm_mul_ewave (a s : ℝ) (z : Pt ℤ) : ‖(a : ℂ) * ewave (ks s) z‖ = |a| := by
  rw [norm_mul, ewave, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, mul_one]

private theorem kEuc_ks (s : ℝ) : kEuc (ks s) = |s| := by
  unfold kEuc
  rw [show ∑ i, ks s i ^ 2 = s ^ 2 by simp [ks, Fin.sum_univ_four], Real.sqrt_sq_eq_abs]

private theorem symbolK0_ks (s : ℝ) : symbolK0 (ks s) 1 1 = ((2 - 2 * Real.cos s : ℝ) : ℂ) := by
  have h1 : hvec (ks s) 1 = 0 := by simp [hvec, ks]
  have hs : hsq (ks s) = 2 - 2 * Real.cos s := by
    unfold hsq
    rw [Fin.sum_univ_four]
    have h2 : hvec (ks s) 2 = 0 := by simp [hvec, ks]
    have h3 : hvec (ks s) 3 = 0 := by simp [hvec, ks]
    rw [h1, h2, h3, show hvec (ks s) 0 = Complex.exp (Complex.I * s) - 1 by simp [hvec, ks],
      Lib.OneStep.normSq_h]
    simp
  simp [symbolK0, Matrix.vecMulVec_apply, h1, hs]

/-- The real part of an entry of the symbol at `k = s e_1`. -/
private theorem re_symbolMat (F : Form N 2) (hF : ∀ p q : Dir × LieIdx N, Summable fun z : Pt ℤ =>
    |F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2]|) (s : ℝ)
    (p q : Dir × LieIdx N) :
    (F.symbolMat (ks s) p q).re = ∑' z : Pt ℤ,
      F ![((0 : Pt ℤ), p.1), (z, q.1)] ![lieBasis N p.2, lieBasis N q.2] * Real.cos (s * (z 0 : ℝ)) := by
  unfold Form.symbolMat
  rw [Matrix.of_apply, Complex.re_tsum]
  · simp only [re_mul_ewave]
  · exact Summable.of_norm_bounded (hF p q) (fun z => (norm_mul_ewave _ s z).le)

private theorem entry_bound (F : Form N 2) (π : ℝ) (hF : F.HasMaxwellFull π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (a b : LieIdx N),
      |∑' z : Pt ℤ, F ![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] ![lieBasis N a, lieBasis N b] *
        Real.cos (s * (z 0 : ℝ)) - π * (if a = b then 2 - 2 * Real.cos s else 0)| ≤ C * |s| ^ 3 := by
  obtain ⟨hrow, C, hC⟩ := hF
  refine ⟨max C 0, le_max_right _ _, fun s a b => ?_⟩
  have hm := hC (ks s)
  rw [kEuc_ks] at hm
  set M := (fun p q => (F.symbolMat (ks s) - (π : ℂ) • symbolK0Full N (ks s)) p q :
      Dir × LieIdx N → Dir × LieIdx N → ℂ)
  have he : ‖M ((1 : Dir), a) ((1 : Dir), b)‖ ≤ C * |s| ^ 3 :=
    ((norm_le_pi_norm (M ((1 : Dir), a)) ((1 : Dir), b)).trans
      (norm_le_pi_norm M ((1 : Dir), a))).trans hm
  have hre : (M ((1 : Dir), a) ((1 : Dir), b)).re = ∑' z : Pt ℤ,
      F ![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] ![lieBasis N a, lieBasis N b] *
        Real.cos (s * (z 0 : ℝ)) - π * (if a = b then 2 - 2 * Real.cos s else 0) := by
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
      re_symbolMat F hrow s]
    congr 1
    simp only [symbolK0Full, Matrix.of_apply]
    split_ifs
    · rw [symbolK0_ks, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp
  rw [← hre]
  calc _ ≤ ‖M ((1 : Dir), a) ((1 : Dir), b)‖ := Complex.abs_re_le_norm _
    _ ≤ C * |s| ^ 3 := he
    _ ≤ max C 0 * |s| ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem vec2_sum_left (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) {ι : Type*}
    [Fintype ι] (c : ι → ℝ) (u : ι → Lie N) (Y : Lie N) :
    M ![∑ a, c a • u a, Y] = ∑ a, c a * M ![u a, Y] := by
  classical
  have e : ∀ w, M ![w, Y] = M.toContinuousLinearMap ![0, Y] 0 w := fun w => by
    rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> simp
  simp only [e, map_sum, map_smul, smul_eq_mul]

private theorem vec2_sum_right (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) {ι : Type*}
    [Fintype ι] (c : ι → ℝ) (u : ι → Lie N) (Y : Lie N) :
    M ![Y, ∑ a, c a • u a] = ∑ a, c a * M ![Y, u a] := by
  classical
  have e : ∀ w, M ![Y, w] = M.toContinuousLinearMap ![Y, 0] 1 w := fun w => by
    rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> simp
  simp only [e, map_sum, map_smul, smul_eq_mul]

/-- `F(e,e')[X,X] = Σ_{α,α'} c_α c_α' F(e,e')[u_α,u_α']`. -/
private theorem vec2_expand (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (X : Lie N) :
    M ![X, X] = ∑ a, ∑ b, (lieBasis N).repr X a * (lieBasis N).repr X b *
      M ![lieBasis N a, lieBasis N b] := by
  conv_lhs => rw [← (lieBasis N).sum_repr X]
  rw [vec2_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vec2_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The bound (★)** on the `(2,2)` entry, read in the coordinates of `X`. -/
theorem kappa_bound (F : Form N 2) (π : ℝ) (hF : F.HasMaxwellFull π) (X : Lie N) (hX : ‖X‖ = 1) :
    ∃ K : ℝ, ∀ s : ℝ, |∑' z : Pt ℤ, F ![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] ![X, X] *
      Real.cos (s * (z 0 : ℝ)) - π * (2 - 2 * Real.cos s)| ≤ K * |s| ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := entry_bound F π hF
  refine ⟨(Fintype.card (LieIdx N) : ℝ) ^ 2 * C, fun s => ?_⟩
  set c : LieIdx N → ℝ := fun a => (lieBasis N).repr X a with hc
  set m : LieIdx N → LieIdx N → ℝ := fun a b => ∑' z : Pt ℤ,
    F ![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] ![lieBasis N a, lieBasis N b] *
      Real.cos (s * (z 0 : ℝ)) with hm
  have hsum : ∀ a b : LieIdx N, Summable fun z : Pt ℤ =>
      F ![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] ![lieBasis N a, lieBasis N b] *
        Real.cos (s * (z 0 : ℝ)) := fun a b =>
    Summable.of_norm_bounded (hF.1 ((1 : Dir), a) ((1 : Dir), b)) (fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hL : ∑' z : Pt ℤ, F ![((0 : Pt ℤ), (1 : Dir)), (z, (1 : Dir))] ![X, X] *
      Real.cos (s * (z 0 : ℝ)) = ∑ a, ∑ b, c a * c b * m a b := by
    simp only [vec2_expand _ X, Finset.sum_mul]
    rw [Summable.tsum_finsetSum (fun a _ => summable_sum fun b _ =>
      (by simpa only [mul_assoc] using (hsum a b).mul_left (c a * c b)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum (fun b _ =>
      (by simpa only [mul_assoc] using (hsum a b).mul_left (c a * c b)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hm, mul_assoc]
    rw [← (hsum a b).tsum_mul_left, ← ((hsum a b).mul_left _).tsum_mul_left]
  have hsq1 : ∑ a, c a * c a = 1 := by
    have := (lieBasis N).sum_inner_mul_inner X X
    simp only [hc, OrthonormalBasis.repr_apply_apply]
    rw [real_inner_self_eq_norm_sq, hX] at this
    simpa [real_inner_comm] using this
  have hR : π * (2 - 2 * Real.cos s) = ∑ a, ∑ b, c a * c b *
      (π * (if a = b then 2 - 2 * Real.cos s else 0)) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, hsq1, one_mul]
  have hc1 : ∀ a, |c a| ≤ 1 := fun a => by
    simp only [hc, OrthonormalBasis.repr_apply_apply]
    calc _ ≤ ‖lieBasis N a‖ * ‖X‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [(lieBasis N).orthonormal.1 a, hX, one_mul]
  rw [hL, hR, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ a, |∑ b, c a * c b * m a b - ∑ b, c a * c b *
        (π * (if a = b then 2 - 2 * Real.cos s else 0))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : LieIdx N, ∑ _b : LieIdx N, C * |s| ^ 3 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [← mul_sub, abs_mul, abs_mul]
        have h1 := hC s a b
        have h2 : |c a| * |c b| ≤ 1 := by
          have := hc1 a; have := hc1 b
          nlinarith [abs_nonneg (c a), abs_nonneg (c b)]
        calc _ ≤ 1 * (C * |s| ^ 3) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

end YMFlow.M2.Proofs.FieldMaxwell
