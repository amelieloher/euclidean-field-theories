module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sum.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import YMFlow.Defs.Group
public import YMFlow.Defs.Lattice
public import YMFlow.Defs.LocalTerms
public import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.PK3
public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Lib.Resolvent.RX3
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Series.PK1
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Torus.Torus09
public import YMFlow.Lib.Ward.PK1
public import YMFlow.Lib.Ward.RV10
public import YMFlow.Lib.Ward.RV7
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.Lib.Ward.Ward11
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Paper.Defs.Perturbative

/-! # `𝒦` on labels, products of sums in `T3`, weights of the joint spaces, cells of the fine links

Copied unchanged except for the namespace and `private`. -/

@[expose] public section
noncomputable section

namespace YMFlow.Lib.Ward

section
-- from YMFlow.M3.Proofs.Compare.kker_lab (YMFlow.M3.Proofs.Compare.Kd)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent
variable {N : ℕ}
theorem kker_lab {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (X : Lie N) (p q : FLab N) :
    tl (Kker W X).lab p q = T3.mk (phiVert W X ![p, q]) := by
  have e1 : (fun m : Fin 2 => (![p, q] m).1) = ![p.1, q.1] := by funext m; fin_cases m <;> rfl
  have e2 : (fun m : Fin 2 => lieBasis N (![p, q] m).2) = ![lieBasis N p.2, lieBasis N q.2] := by
    funext m; fin_cases m <;> rfl
  show T3.mk (fun m => Kker W X m p.1 q.1 p.2 q.2) = T3.mk (phiVert W X ![p, q])
  unfold Kker phiVert transK transDerivW
  rw [e1, e2]

end

section
-- from YMFlow.M3.Proofs.Generator.cel_link (YMFlow.M3.Proofs.Generator.Loc)
open YMFlow YMFlow.Lib.Ward
open scoped Topology
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem cel_link : Cel linkSites (fun i : Dir => ((0, i) : Link ℤ)) :=
  fun s => ⟨s.1, s.2, by simp [linkSites]⟩

end

section
-- from YMFlow.M3.Proofs.Generator.ll_Kker (YMFlow.M3.Proofs.Generator.Loc)
open YMFlow YMFlow.Lib.Ward
open scoped Topology
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
theorem ll_Kker (W : LocalTerms N c Cj) (X : Lie N) :
    LL (wS linkSites) (wS linkSites) (tl (Kker W X).lab) := by
  have e : tl (Kker W X).lab = fun i j => tT (PhL W X [i, j]) := by
    funext i j
    refine T3.ext fun n => ?_
    rw [tT_apply]
    refine congrArg (taylorCoeff n) (funext fun t => ?_)
    refine Eq.trans ?_ (PhL_ofFn W X ![i, j] t).symm
    unfold transK transDerivW
    have h1 : (fun m => (![i, j] m).1) = ![i.1, j.1] := by funext m; fin_cases m <;> rfl
    have h2 : (fun m => lieBasis N (![i, j] m).2) = ![lieBasis N i.2, lieBasis N j.2] := by
      funext m; fin_cases m <;> rfl
    rw [h1, h2]
  rw [e]
  have h := (actCv_one W X).c2 fun i l => (YMFlow.Lib.Taylor.contDiff_tsum_dD W X (dL i) (l.map dL) 2).contDiffAt
  refine ll_of_dec (h.dec sok_link cel_link sok_link fun i K => ?_) (fun _ _ => one_le_dd _ _)
    (wS_one_le _) (wS_one_le _) (fun _ _ => w_le_dd _ _) fun _ _ => by rw [dd_comm]; exact w_le_dd _ _
  obtain ⟨E, hE⟩ := actDc_one W X i 1 K
  exact ⟨E, fun j => by simpa using hE [j] rfl⟩

end

section
-- from YMFlow.M3.Proofs.Ends.tsum_mul_T3 (YMFlow.M3.Proofs.Ends.DressB)
open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)
variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ} {I J I₁ I₂ : Type}
/-- The product of two absolutely convergent sums. -/
theorem tsum_mul_T3 {A B : Type} {f : A → T3} {g : B → T3} (hf : Sm f) (hg : Sm g) :
    (Sm fun p : A × B => f p.1 * g p.2) ∧ ∑' p : A × B, f p.1 * g p.2 = (∑' a, f a) * ∑' b, g b := by
  have h : Sm fun p : A × B => f p.1 * g p.2 :=
    Sm.of_le (Summable.mul_of_nonneg hf hg (fun _ => n3_nonneg _) fun _ => n3_nonneg _) fun p => n3_mul_le _ _
  refine ⟨h, ?_⟩
  rw [h.tsum_prod, ← hf.summable.tsum_mul_right]
  exact tsum_congr fun a => hg.summable.tsum_mul_left (f a)

end

section
-- from YMFlow.M3.Proofs.Joint.isWt_sites (YMFlow.M3.Proofs.Joint.Fr)
open YMFlow YMFlow.Lib.Ward
variable {N : ℕ}
variable {X : Lie N} {b : ℕ} {κ κ₀ κ' κ'' : JSpace}
theorem isWt_sites (hb : 1 ≤ b) (κ : JSpace) : IsWt (wS (N := N) (κ.sites b)) := by
  cases κ with
  | joint =>
    refine ⟨fun p => ?_, ?_⟩
    · unfold wS
      linarith [YMFlow.Lib.Misc.enorm4_nonneg ((JSpace.joint.sites b).pos p.1)]
    · have e : (fun p : JLink × LieIdx N => (wS (N := N) (JSpace.joint.sites b) p ^ 6)⁻¹) ∘
          (Equiv.sumProdDistrib (Link ℤ) (Link ℤ) (LieIdx N)).symm =
          Sum.elim (fun p => (wS (N := N) (fineLinkSites b) p ^ 6)⁻¹)
            (fun p => (wS (N := N) linkSites p ^ 6)⁻¹) := by
        funext p
        rcases p with p | p <;> rfl
      refine (Equiv.summable_iff (Equiv.sumProdDistrib (Link ℤ) (Link ℤ) (LieIdx N)).symm).1 ?_
      rw [e]
      exact Summable.sum _ (YMFlow.Lib.Resolvent.isWt_fineLink hb).summ isWt_link.summ
  | fineL => exact YMFlow.Lib.Resolvent.isWt_fineLink hb
  | coarseL => exact isWt_link
  | fineP => exact YMFlow.Lib.Resolvent.isWt_finePt hb
  | coarseP => exact isWt_pt

end

section
-- from YMFlow.M3.Proofs.Ends.finCell_fineLink (YMFlow.M3.Proofs.Ends.ConvEnds)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward
variable {N : ℕ} {ε c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {K : Construction N ε} {X : Lie N}
theorem finCell_fineLink {b : ℕ} (hb : 0 < b) : FinCell (fineLinkSites b) := by
  obtain ⟨E, hE⟩ := finCell_jointLink hb
  refine ⟨E.toLeft, fun s => ?_⟩
  obtain ⟨u, e, he, h⟩ := hE (.inl s)
  cases e with
  | inl e => exact ⟨u, e, Finset.mem_toLeft.2 he, Sum.inl_injective h⟩
  | inr e => cases h

end

end YMFlow.Lib.Ward
