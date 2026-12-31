module

public import YMFlow.M1.Proofs.Sbar.FamInv
public import Mathlib.Tactic.Abel
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Taylor.Taylor09

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

theorem applyLink_fst_eq (σ : PointSym) (e : Link ℤ) : Lib.Taylor.lkS (σ.toSym : Sym ℤ) e = Lib.LatticeSym.linkMap σ e := rfl

theorem pullL_one_apply (σ : PointSym) (X' : Finset (Link ℤ))
    (A : X'.image (Lib.Taylor.lkS (σ.toSym : Sym ℤ)) → Lie N) (e : X') :
    Lib.Taylor.pullL (σ.toSym : Sym ℤ) X' 1 A e =
      (if σ.2 (σ.1 e.1.2) then (-1 : ℝ) else 1) •
        A ⟨Lib.Taylor.lkS (σ.toSym : Sym ℤ) e.1, Finset.mem_image_of_mem _ e.2⟩ := by
  rw [Lib.Taylor.pullL_apply, Lib.Taylor.twL_apply]
  obtain ⟨⟨x, i⟩, hx⟩ := e
  have h : ((σ.toSym : Sym ℤ).applyLink (x, i)).2 = !(σ.2 (σ.1 i)) := by
    simp only [Sym.applyLink, PointSym.toSym]
    split_ifs with h <;> simp [h]
  simp only [h]
  by_cases hf : σ.2 (σ.1 i) = true
  · simp [hf, Lib.SUChart.adSU_one]
  · have : σ.2 (σ.1 i) = false := by simpa using hf
    simp [this]

theorem sum_ap_smul (σ : PointSym) (x : Pt ℤ) (w : Dir → Lie N) :
    ∑ k, (((Lib.LatticeSym.ap σ x k : ℤ) : ℝ)) • w k =
      ∑ m, ((x m : ℤ) : ℝ) • ((if σ.2 (σ.1 m) then (-1 : ℝ) else 1) • w (σ.1 m)) := by
  rw [← Equiv.sum_comp σ.1 (fun k => (((Lib.LatticeSym.ap σ x k : ℤ) : ℝ)) • w k)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Lib.LatticeSym.ap_def]
  simp only [Equiv.symm_apply_apply, smul_smul]
  congr 1
  split_ifs <;> simp

theorem isAffineZ_pullL (σ : PointSym) (X' : Finset (Link ℤ))
    (A : X'.image (Lib.Taylor.lkS (σ.toSym : Sym ℤ)) → Lie N) (hA : IsAffineZ A) :
    IsAffineZ (Lib.Taylor.pullL (σ.toSym : Sym ℤ) X' 1 A) := by
  obtain ⟨v, w, hA⟩ := hA
  refine ⟨fun i => (if σ.2 (σ.1 i) then (-1 : ℝ) else 1) •
      (v (σ.1 i) - (if σ.2 (σ.1 i) then w (σ.1 i) (σ.1 i) else 0)),
    fun i m => ((if σ.2 (σ.1 i) then (-1 : ℝ) else 1) * (if σ.2 (σ.1 m) then (-1 : ℝ) else 1)) •
      w (σ.1 i) (σ.1 m), fun e => ?_⟩
  rw [pullL_one_apply, hA]
  obtain ⟨⟨x, i⟩, hx⟩ := e
  simp only [applyLink_fst_eq, Lib.LatticeSym.lk_def]
  have hsum := sum_ap_smul σ x (w (σ.1 i))
  by_cases hf : σ.2 (σ.1 i) = true
  · simp only [hf, if_true]
    have : ∑ k, (((Lib.LatticeSym.ap σ x - unit (σ.1 i) : Pt ℤ) k : ℤ) : ℝ) • w (σ.1 i) k =
        ∑ k, (((Lib.LatticeSym.ap σ x k : ℤ) : ℝ)) • w (σ.1 i) k - w (σ.1 i) (σ.1 i) := by
      simp only [Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
      congr 1
      simp [unit, Pi.single_apply]
    rw [this, hsum]
    simp only [smul_sub, smul_add, smul_smul, Finset.smul_sum, neg_smul, one_smul,
      neg_mul, one_mul, smul_neg]
    abel
  · have hf' : σ.2 (σ.1 i) = false := by simpa using hf
    simp only [hf', Bool.false_eq_true, if_false]
    rw [hsum]
    simp only [smul_add, one_smul, sub_zero, one_mul, Finset.smul_sum, smul_smul]

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem tm_affine {p : PointSym × Finset (Link (Torus L))} (hp : p ∈ idx L α)
    (Y : Finset (Link ℤ)) (hk : key p = Y) (A A' : Y → Lie N) (hA : IsAffineZ A)
    (hA' : IsAffineZ A') : derivX (tm d.E p) Y 1 2 ![A, A'] = 0 := by
  subst hk
  obtain ⟨hr, hne⟩ := (mem_idx p).1 hp
  have h := Lib.Taylor.derivX_pull_apply (p.1.toSym : Sym ℤ) (et_dependsOn d.E p.2 (d.E_dep p.2))
    (1 : Field ℤ (SU N)) 2 ![A, A']
  have h2 : derivX (tm d.E p) (key p) 1 2 ![A, A'] =
      derivX (et d.E p.2) (liftSet p.2) ((p.1.toSym : Sym ℤ).pull 1) 2
        (fun l => Lib.Taylor.pullL (p.1.toSym : Sym ℤ) (liftSet p.2) 1 (![A, A'] l)) := h
  rw [h2, Lib.LatticeSym.pull_one']
  have h3 : (fun l => Lib.Taylor.pullL (p.1.toSym : Sym ℤ) (liftSet p.2) 1 (![A, A'] l)) =
      ![Lib.Taylor.pullL (p.1.toSym : Sym ℤ) (liftSet p.2) 1 A, Lib.Taylor.pullL (p.1.toSym : Sym ℤ) (liftSet p.2) 1 A'] := by
    funext l
    fin_cases l <;> rfl
  rw [h3]
  exact et_affine d p.2 hne hr.2 _ _ (isAffineZ_pullL p.1 _ A hA) (isAffineZ_pullL p.1 _ A' hA')

theorem eY_affine (Y : Finset (Link ℤ)) (A A' : Y → Lie N) (hA : IsAffineZ A)
    (hA' : IsAffineZ A') : derivX (eY d.E α Y) Y 1 2 ![A, A'] = 0 := by
  have h : eY d.E α Y = fun V => Lib.OneStep.fac L * ∑ p ∈ (idx L α).filter (fun p => key p = Y), tm d.E p V := rfl
  rw [h, Lib.Taylor.derivX_avg_eq _ _ _ Y 1 2 (fun p hp => ?_)]
  · simp only [smul_apply, sum_apply]
    rw [Finset.sum_eq_zero, smul_zero]
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact tm_affine d h1 Y h2 A A' hA hA'
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have := tm_isCk d (p := p)
    rw [h2] at this
    exact Lib.Taylor.contDiffAt_nat_of_isCk (k := 6) this 1 (by norm_num)

end

end YMFlow.M1.Sbar
