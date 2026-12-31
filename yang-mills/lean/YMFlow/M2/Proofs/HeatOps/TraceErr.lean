module

public import YMFlow.M2.Proofs.HeatOps.Trace
public import YMFlow.M2.Proofs.HeatOps.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series02

/-!
# x.heatops: the trace error `‖E_L F‖_r ≤ C e^{-rL/2} ‖F‖_{2r}`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem mul_pdist_le (x y v : Pt ℤ) (L : ℕ) : L * pdist v 0 ≤ pdist x y + pdist x (y + (L : ℤ) • v) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset Dir) Finset.univ_nonempty
    (fun k => CoordAbs.cabs (v k - (0 : Pt ℤ) k))
  have hv : pdist v 0 = (v k).natAbs := by
    rw [pdist, hk]
    simp [CoordAbs.cabs]
  rw [hv]
  have h1 := Lib.LatticeSym.natAbs_le_pdist x y k
  have h2 := Lib.LatticeSym.natAbs_le_pdist x (y + (L : ℤ) • v) k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  have h3 : ((L : ℤ) * v k).natAbs ≤ (x k - y k).natAbs + (x k - (y k + L * v k)).natAbs := by
    have := Int.natAbs_sub_le (x k - y k) (x k - (y k + L * v k))
    rw [show x k - y k - (x k - (y k + L * v k)) = L * v k by ring] at this
    exact this
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h3
  omega

theorem one_le_pdist {v : Pt ℤ} (hv : v ≠ 0) : 1 ≤ pdist v 0 := by
  by_contra h
  have h0 : pdist v 0 ≤ 0 := by omega
  rw [Lib.LatticeSym.pdist_le_iff] at h0
  exact hv (funext fun k => by have := h0 k; simp at this; simpa using this)

theorem perErr_bound {b : ℕ} {Lf : ℕ+} {Γ : Link ℤ → Link ℤ → ℝ} {r c₀ C₀ : ℝ} (hr : 0 < r) (hrc : r ≤ c₀)
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) (x y : FineZ b) :
    ‖perErr b Lf Γ x y‖ₑ ≤ ENNReal.ofReal (C₀ * Lib.Misc.Sp (r / 2) * Real.exp (-(r * (Lf : ℝ) / 2))) *
      ENNReal.ofReal (Real.exp (r * pdist x.1.1 y.1.1)) := by
  have hC : 0 ≤ C₀ := by
    have h := (abs_nonneg _).trans (hΓ x.1 x.1)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  set dxy : ℝ := (pdist x.1.1 y.1.1 : ℝ)
  set K : ℝ := C₀ * Real.exp (r * dxy) * Real.exp (-(r * (Lf : ℝ) / 2))
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ v : {v : Pt ℤ // v ≠ 0}, ‖Γ x.1 (y.1.1 + (Lf : ℤ) • v.1, y.1.2)‖ₑ ≤
      ENNReal.ofReal (K * Real.exp (-(r / 2 * (pdist v.1 0 : ℝ)))) := by
    intro v
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((hΓ _ _).trans ?_)
    have h1 := mul_pdist_le x.1.1 y.1.1 v.1 Lf
    have h2 := one_le_pdist v.2
    set D : ℕ := pdist x.1.1 (y.1.1 + (Lf : ℤ) • v.1)
    have hD : ldist x.1 (y.1.1 + (Lf : ℤ) • v.1, y.1.2) = D := rfl
    rw [hD]
    have hL1 : (1 : ℝ) ≤ (Lf : ℝ) := by exact_mod_cast Lf.pos
    have h1' : ((Lf : ℕ) : ℝ) * (pdist v.1 0 : ℝ) ≤ (pdist x.1.1 y.1.1 : ℝ) + D := by exact_mod_cast h1
    have h2' : (1 : ℝ) ≤ (pdist v.1 0 : ℝ) := by exact_mod_cast h2
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    simp only [K, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have e1 := mul_nonneg hr.le (mul_nonneg (sub_nonneg.2 hL1) (sub_nonneg.2 h2'))
    have e2 := mul_nonneg (sub_nonneg.2 hrc) hD0
    have e3 := mul_le_mul_of_nonneg_left h1' hr.le
    nlinarith
  calc ‖perErr b Lf Γ x y‖ₑ ≤ ∑' v : {v : Pt ℤ // v ≠ 0}, ‖Γ x.1 (y.1.1 + (Lf : ℤ) • v.1, y.1.2)‖ₑ :=
        enorm_tsum_le_tsum_enorm
    _ ≤ ∑' v : {v : Pt ℤ // v ≠ 0}, ENNReal.ofReal (K * Real.exp (-(r / 2 * (pdist v.1 0 : ℝ)))) :=
        ENNReal.tsum_le_tsum hpt
    _ ≤ ∑' v : Pt ℤ, ENNReal.ofReal (K * Real.exp (-(r / 2 * (pdist v 0 : ℝ)))) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun v : Pt ℤ => ENNReal.ofReal (K * Real.exp (-(r / 2 * (pdist v 0 : ℝ)))))
    _ = ENNReal.ofReal K * ENNReal.ofReal (Lib.Misc.Sp (r / 2)) := by
        simp only [ENNReal.ofReal_mul hK]
        rw [ENNReal.tsum_mul_left, Lib.Misc.Sp, ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
          (Lib.Series.summable_exp_pt (by positivity))]
    _ = _ := by
        rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by have := Lib.Misc.Sp_nonneg (r / 2); positivity)]
        congr 1
        simp only [K]
        ring

theorem traceErr_clause (N : ℕ) : HeatOps.TraceErr N := by
  intro r c₀ C₀ hr hrc
  refine ⟨C₀ * Lib.Misc.Sp (r / 2), fun b Lf Γ d F hΓ => ?_⟩
  set G := ENNReal.ofReal (C₀ * Lib.Misc.Sp (r / 2) * Real.exp (-(r * (Lf : ℝ) / 2)))
  have hw : ∀ (t : FineZ b × FineZ b × LieIdx N) (s : Fin d → MSlot (FineZ b) (Link ℤ) N),
      ENNReal.ofReal (Real.exp (r * posDiam (posZ b) (fun k => (s k).1))) * ‖perErr b Lf Γ t.1 t.2.1‖ₑ ≤
        G * ENNReal.ofReal (Real.exp (2 * r * posDiam (posZ b) (fun k => (traceArg t s k).1))) := by
    intro t s
    have h1 := perErr_bound (Lf := Lf) hr hrc hΓ t.1 t.2.1
    have hd1 := posDiam_le_traceArg (posZ b) t s
    have hd2 := Lib.LatticeSym.pdist_le_posDiam (posZ b) (fun k => (traceArg t s k).1) 0 1
    simp only [traceArg, Fin.cons_zero, Fin.cons_one, posZ] at hd2
    calc ENNReal.ofReal (Real.exp (r * posDiam (posZ b) (fun k => (s k).1))) * ‖perErr b Lf Γ t.1 t.2.1‖ₑ
        ≤ ENNReal.ofReal (Real.exp (r * posDiam (posZ b) (fun k => (s k).1))) *
            (G * ENNReal.ofReal (Real.exp (r * pdist t.1.1.1 t.2.1.1.1))) := mul_le_mul_right h1 _
      _ = G * ENNReal.ofReal (Real.exp (r * posDiam (posZ b) (fun k => (s k).1) +
            r * pdist t.1.1.1 t.2.1.1.1)) := by rw [Lib.Misc.ofReal_exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
          have e1 : ((posDiam (posZ b) (fun k => (s k).1) : ℕ) : ℝ) ≤
              posDiam (posZ b) (fun k => (traceArg t s k).1) := by exact_mod_cast hd1
          have e2 : ((pdist t.1.1.1 t.2.1.1.1 : ℕ) : ℝ) ≤
              posDiam (posZ b) (fun k => (traceArg t s k).1) := by exact_mod_cast hd2
          nlinarith
  rw [Lib.Series.kernANorm_eq]
  refine iSup₂_le fun x i => ?_
  refine (Lib.Series.anch_mono (posZ b) r (fun s => ?_) x i).trans (anch_trAbs_le (posZ b) r (2 * r) _ F G hw x i)
  exact enorm_tsum_le_tsum_enorm

end YMFlow.M2.Proofs.HeatOps
