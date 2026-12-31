module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# YMFlow.Lib.LatticeSym.LatticeSym02

Library subject `LatticeSym`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HeatOps.Basic`
- `YMFlow.M2.Proofs.Completion.Symm`
- `YMFlow.M2.Proofs.Halving.Sym`
- `YMFlow.M2.Proofs.ThirdGauge.Path`
- `YMFlow.M2.Proofs.CritField.Inst.ZMain`
- `YMFlow.M2.Proofs.CritField.Inst.TMain`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem pdist_le_posDiam {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {d : ℕ} (es : Fin d → X)
    (a b : Fin d) : pdist (pos (es a)) (pos (es b)) ≤ YMFlow.M2.posDiam pos es :=
  Finset.le_sup (f := fun st : Fin d × Fin d => pdist (pos (es st.1)) (pos (es st.2))) (Finset.mem_univ (a, b))

theorem pdist_triangle_HeatOps {R : Type} [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] (x y z : Pt R) :
    pdist x z ≤ pdist x y + pdist y z := by
  unfold pdist
  refine Finset.sup_le fun i hi => ?_
  have h := YMFlow.M2.CoordAbsLaws.add_le (x i - y i) (y i - z i)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Nat.add_le_add (Finset.le_sup (f := fun i => CoordAbs.cabs (x i - y i)) hi)
    (Finset.le_sup (f := fun i => CoordAbs.cabs (y i - z i)) hi))

theorem pdist_comm'_HeatOps {R : Type} [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] (x y : Pt R) :
    pdist x y = pdist y x := by
  unfold pdist
  congr 1
  funext i
  rw [← YMFlow.M2.CoordAbsLaws.neg (x i - y i), neg_sub]

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {N : ℕ}

theorem idPS_mulPS (σ : PointSym) : mulPS idPS σ = σ := by
  refine Prod.ext (Equiv.ext fun i => rfl) (funext fun k => ?_)
  simp [mulPS, idPS]
  rfl

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open MeasureTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}

theorem iter3_swap01 (hg : ContDiff ℝ 3 g) (x v0 v1 v2 : E) :
    iteratedFDeriv ℝ 3 g x ![v0, v1, v2] = iteratedFDeriv ℝ 3 g x ![v1, v0, v2] := by
  have h2 : ContDiff ℝ 2 (fun y => fderiv ℝ g y) := hg.fderiv_right (by norm_num)
  have hs := IsSymmSndFDerivAt.iteratedFDeriv_cons (x := x) (v := v0) (w := v1)
    (hf := h2.contDiffAt.isSymmSndFDerivAt (by simp))
  rw [iteratedFDeriv_succ_apply_right (n := 2) ![v0, v1, v2],
    iteratedFDeriv_succ_apply_right (n := 2) ![v1, v0, v2]]
  have t1 : (Fin.init ![v0, v1, v2] : Fin 2 → E) = ![v0, v1] := by
    funext i; fin_cases i <;> rfl
  have t2 : (Fin.init ![v1, v0, v2] : Fin 2 → E) = ![v1, v0] := by
    funext i; fin_cases i <;> rfl
  rw [t1, t2, hs]
  rfl

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open MeasureTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem iter3_fin3 {α : Type} (w : Fin 3 → α) : w = ![w 0, w 1, w 2] := by
  funext i; fin_cases i <;> rfl

theorem pdist_le_of_ThirdGauge {x y z : Pt ℤ} (h : ∀ k, (x k - z k).natAbs ≤ (x k - y k).natAbs) :
    pdist x z ≤ pdist x y :=
  Finset.sup_le fun k _ => (h k).trans (YMFlow.Lib.LatticeSym.natAbs_le_pdist x y k)

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W0 : LocalAction N c Cj}
  {η CG cM r ρB : ℝ}

theorem cell_le {b : ℕ} (hb : 0 < b) (x y : ℤ) : (x / (b : ℤ) - y / (b : ℤ)).natAbs ≤ (x - y).natAbs := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  wlog hxy : y ≤ x generalizing x y with H
  · have := H y x (by omega)
    rwa [← Int.natAbs_neg (x / (b : ℤ) - y / (b : ℤ)), ← Int.natAbs_neg (x - y), neg_sub, neg_sub]
  have h1 : y / (b : ℤ) ≤ x / (b : ℤ) := Int.ediv_le_ediv hb' hxy
  have h2 : x / (b : ℤ) ≤ y / (b : ℤ) + (x - y) := by
    have h3 : x ≤ y + (x - y) * b := by nlinarith
    calc x / (b : ℤ) ≤ (y + (x - y) * b) / (b : ℤ) := Int.ediv_le_ediv hb' h3
      _ = _ := Int.add_mul_ediv_right _ _ hb'.ne'
  omega

theorem pdist_cellZ_le {b : ℕ} (hb : 0 < b) (x y : Pt ℤ) : pdist (YMFlow.M2.cellZ b x) (YMFlow.M2.cellZ b y) ≤ pdist x y := by
  rw [YMFlow.Lib.LatticeSym.pdist_le_iff_CondExp]
  exact fun i => (cell_le hb (x i) (y i)).trans (cabs_le_pdist x y i)

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W0 : LocalAction N c Cj} {Lc Lf : ℕ+}
  {η CG cM r ρB : ℝ}

theorem pdist_cellT_le {b : ℕ} (hL : (Lf : ℕ) = b * Lc) (x y : Pt (Torus Lf)) :
    pdist (YMFlow.M2.cellT b Lc x) (YMFlow.M2.cellT b Lc y) ≤ pdist x y := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hL; exact Lf.pos.ne' hL
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [YMFlow.Lib.LatticeSym.pdist_le_iff_CondExp]
  intro i
  set m : ℤ := ZMod.valMinAbs (x i - y i)
  have h1 : (((x i).val : ℤ) : ZMod (Lf : ℕ)) = (((y i).val + m : ℤ) : ZMod (Lf : ℕ)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.coe_valMinAbs, add_sub_cancel]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h2 : ((x i).val : ℤ) / b = ((y i).val + m) / b + -(Lc * k) := by
    have e1 : ((x i).val : ℤ) = ((y i).val + m) + (-(Lc * k)) * b := by
      have e2 : ((Lf : ℕ) : ℤ) = b * Lc := by exact_mod_cast hL
      rw [e2] at hk
      linear_combination -hk
    rw [e1, Int.add_mul_ediv_right _ _ hb']
  have h3 : YMFlow.M2.cellT b Lc x i - YMFlow.M2.cellT b Lc y i =
      ((((y i).val + m) / b - ((y i).val : ℤ) / b : ℤ) : ZMod (Lc : ℕ)) := by
    have e1 : YMFlow.M2.cellT b Lc x i = ((((x i).val : ℤ) / b : ℤ) : ZMod (Lc : ℕ)) := by
      show (((x i).val / b : ℕ) : ZMod (Lc : ℕ)) = _
      rw [← Int.cast_natCast, Int.natCast_div]
    have e2 : YMFlow.M2.cellT b Lc y i = ((((y i).val : ℤ) / b : ℤ) : ZMod (Lc : ℕ)) := by
      show (((y i).val / b : ℕ) : ZMod (Lc : ℕ)) = _
      rw [← Int.cast_natCast, Int.natCast_div]
    rw [e1, e2, h2]
    push_cast
    rw [ZMod.natCast_self, zero_mul, neg_zero, add_zero]
  rw [h3]
  refine (YMFlow.Lib.Graphs.natAbs_valMinAbs_cast_le _).trans ((cell_le hb _ _).trans ?_)
  rw [add_sub_cancel_left]
  exact cabs_le_pdist x y i

end YMFlow.Lib.LatticeSym
