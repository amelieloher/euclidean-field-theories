module

public import YMFlow.M2.Proofs.HeatGauss.PartP
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Lib.Taylor.Taylor23

/-!
# x.heatgauss, helper: the mixed derivatives of a homogeneous form along `Σ t_i B_i`

For a coarse kernel `F` of degree `d`, `formD F B = Σ_{c,α} F(c,α) Π_m ⟨u_{α_m}, B_{c_m}⟩`. Along `B = Σ_i t_i B_i`,
`t ∈ ℝ^l`, it is a sum of products of `d` linear forms of `t`: the `l`-th derivative at `0` in the directions `e_i` is
`l! F[B_1, …, B_l]` for a symmetric `F` of degree `l` (`iteratedFDeriv_comp_diagonal`), and `0` for `d ≠ l` (the
function is homogeneous of degree `d`, `iteratedFDeriv_comp_const_smul`).
-/

public section

noncomputable section

open Finset

namespace YMFlow.M2.Proofs.HeatGauss

open YMFlow YMFlow.M2

section Analytic

variable {l : ℕ}

theorem iteratedFDeriv_prod_linear (φ : Fin l → (Fin l → ℝ) →L[ℝ] ℝ) (x : Fin l → ℝ) (v : Fin l → Fin l → ℝ) :
    iteratedFDeriv ℝ l (fun t => ∏ m, φ m t) x v = ∑ σ : Equiv.Perm (Fin l), ∏ m, φ m (v (σ m)) := by
  set f := (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin l) ℝ).compContinuousLinearMap φ
  have e : (fun t => ∏ m, φ m t) = fun t => f (fun _ => t) := by
    funext t
    simp [f]
  rw [e, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  simp [f]

theorem iteratedFDeriv_zero_of_homog (g : (Fin l → ℝ) → ℝ) (hg : ContDiff ℝ l g) (d : ℕ) (hd : d ≠ l)
    (hh : ∀ t, g ((2 : ℝ) • t) = 2 ^ d * g t) : iteratedFDeriv ℝ l g 0 = 0 := by
  have h1 := congrFun (iteratedFDeriv_comp_const_smul (2 : ℝ) hg) 0
  have h2 : (fun z => g ((2 : ℝ) • z)) = fun z => (2 : ℝ) ^ d • g z := funext fun z => by
    rw [hh, smul_eq_mul]
  rw [h2, iteratedFDeriv_const_smul_apply' hg.contDiffAt, smul_zero] at h1
  have h3 : ((2 : ℝ) ^ d - 2 ^ l) • iteratedFDeriv ℝ l g 0 = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.1 h3 with h | h
  · exact absurd (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (sub_eq_zero.1 h)) hd
  · exact h

end Analytic

section Form

variable {N : ℕ} {Co : Type} [Fintype Co]

theorem evalFin_eq_formE {d : ℕ} (F : CKern Co N d) (B : Co → Lie N) :
    F.evalFin (Finsupp.equivFunOnFinite.symm B) = Lib.Taylor.formE F B := by
  unfold CKern.evalFin Lib.Taylor.formE
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => Finset.sum_eq_zero fun α _ => ?_
  rw [Fintype.mem_piFinset] at hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  rw [Finsupp.notMem_support_iff] at hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, inner_zero_right]), mul_zero]

variable {l : ℕ}

/-- The linear form `t ↦ ⟨u_a, (Σ_i t_i B_i)(c)⟩`. -/
@[expose] def lineF (Bs : Fin l → Co → Lie N) (c : Co) (a : LieIdx N) : (Fin l → ℝ) →L[ℝ] ℝ :=
  ∑ i, inner ℝ (lieBasis N a) (Bs i c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l => ℝ) i

omit [Fintype Co] in
theorem lineF_apply (Bs : Fin l → Co → Lie N) (c : Co) (a : LieIdx N) (t : Fin l → ℝ) :
    lineF Bs c a t = inner ℝ (lieBasis N a) ((∑ i, t i • Bs i) c) := by
  simp [lineF, inner_sum, inner_smul_right, mul_comm]

omit [Fintype Co] in
theorem lineF_single (Bs : Fin l → Co → Lie N) (c : Co) (a : LieIdx N) (j : Fin l) :
    lineF Bs c a (Pi.single j 1) = inner ℝ (lieBasis N a) (Bs j c) := by
  simp [lineF, Pi.single_apply]

theorem formE_line {d : ℕ} (F : CKern Co N d) (Bs : Fin l → Co → Lie N) (t : Fin l → ℝ) :
    Lib.Taylor.formE F (∑ i, t i • Bs i) = ∑ c : Fin d → Co, ∑ α : Fin d → LieIdx N,
      F (fun i => (c i, α i)) * ∏ m, lineF Bs (c m) (α m) t := by
  unfold Lib.Taylor.formE
  simp only [lineF_apply]

theorem contDiff_formE {d : ℕ} (F : CKern Co N d) (Bs : Fin l → Co → Lie N) (n : ℕ) :
    ContDiff ℝ n (fun t : Fin l → ℝ => Lib.Taylor.formE F (∑ i, t i • Bs i)) := by
  simp only [formE_line]
  exact ContDiff.sum fun c _ => ContDiff.sum fun α _ =>
    contDiff_const.mul (contDiff_prod fun m _ => (lineF Bs (c m) (α m)).contDiff)

theorem iteratedFDeriv_formE_ne {d : ℕ} (F : CKern Co N d) (Bs : Fin l → Co → Lie N) (hd : d ≠ l) :
    iteratedFDeriv ℝ l (fun t : Fin l → ℝ => Lib.Taylor.formE F (∑ i, t i • Bs i)) 0 = 0 := by
  refine iteratedFDeriv_zero_of_homog _ (contDiff_formE F Bs l) d hd fun t => ?_
  rw [← Lib.Taylor.formE_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

/-- The symmetric case of a reindexing: a permutation of the slots does not change the full sum. -/
theorem sum_perm_eq (F : CKern Co N l) (hF : ∀ (σ : Equiv.Perm (Fin l)) s, F (s ∘ σ) = F s)
    (Bs : Fin l → Co → Lie N) (σ : Equiv.Perm (Fin l)) :
    ∑ c : Fin l → Co, ∑ α : Fin l → LieIdx N,
      F (fun i => (c i, α i)) * ∏ m, inner ℝ (lieBasis N (α m)) (Bs (σ m) (c m)) =
    ∑ c : Fin l → Co, ∑ α : Fin l → LieIdx N,
      F (fun i => (c i, α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (Bs i (c i)) := by
  conv_rhs => rw [← (σ.arrowCongr (Equiv.refl Co)).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← (σ.arrowCongr (Equiv.refl (LieIdx N))).sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 := hF σ.symm (fun i => (c i, α i))
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  conv_rhs => rw [← Equiv.prod_comp σ]
  simp only [Equiv.symm_apply_apply]
  congr 1
  exact h1.symm

theorem iteratedFDeriv_formE_eq (F : CKern Co N l) (hF : ∀ (σ : Equiv.Perm (Fin l)) s, F (s ∘ σ) = F s)
    (Bs : Fin l → Co → Lie N) :
    iteratedFDeriv ℝ l (fun t : Fin l → ℝ => Lib.Taylor.formE F (∑ i, t i • Bs i)) 0 (fun i => Pi.single i 1) =
      (l.factorial : ℝ) * ∑ c : Fin l → Co, ∑ α : Fin l → LieIdx N,
        F (fun i => (c i, α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (Bs i (c i)) := by
  simp only [formE_line]
  have hc : ∀ (c : Fin l → Co) (α : Fin l → LieIdx N), ContDiff ℝ l
      (fun t : Fin l → ℝ => F (fun i => (c i, α i)) * ∏ m, lineF Bs (c m) (α m) t) := fun c α =>
    contDiff_const.mul (contDiff_prod fun m _ => (lineF Bs (c m) (α m)).contDiff)
  rw [iteratedFDeriv_fun_sum_apply (f := fun c t => ∑ α : Fin l → LieIdx N,
      F (fun i => (c i, α i)) * ∏ m, lineF Bs (c m) (α m) t)
    fun c _ => (ContDiff.sum fun α _ => hc c α).contDiffAt]
  simp only [_root_.sum_apply]
  have e2 : ∀ c : Fin l → Co, iteratedFDeriv ℝ l (fun t => ∑ α : Fin l → LieIdx N,
      F (fun i => (c i, α i)) * ∏ m, lineF Bs (c m) (α m) t) 0 (fun i => Pi.single i 1) =
      ∑ α : Fin l → LieIdx N, F (fun i => (c i, α i)) *
        ∑ σ : Equiv.Perm (Fin l), ∏ m, inner ℝ (lieBasis N (α m)) (Bs (σ m) (c m)) := by
    intro c
    rw [iteratedFDeriv_fun_sum_apply (f := fun α t => F (fun i => (c i, α i)) * ∏ m, lineF Bs (c m) (α m) t)
      fun α _ => (hc c α).contDiffAt]
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [← smul_eq_mul (a := F _)]
    rw [iteratedFDeriv_const_smul_apply' (contDiff_prod fun m _ => (lineF Bs (c m) (α m)).contDiff).contDiffAt,
      _root_.smul_apply, iteratedFDeriv_prod_linear]
    simp only [lineF_single]
  simp only [e2, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  simp only [sum_perm_eq F hF Bs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]

end Form

end YMFlow.M2.Proofs.HeatGauss
