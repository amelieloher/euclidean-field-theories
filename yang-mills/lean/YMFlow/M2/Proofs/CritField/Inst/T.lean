module

public import YMFlow.M2.Proofs.CritField.Inst.Z
public import YMFlow.Paper.Defs.Formal
public import YMFlow.M2.Proofs.CritField.Lat.Fix
public import YMFlow.M1.Defs.Torus
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Critical.Critical09
import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Torus.Torus08

/-!
# The instance of a torus
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology Matrix
open Filter

namespace YMFlow.M2.Proofs.CritField

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁} {Lc Lf : ℕ+}

variable {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h}

open Classical in
/-- The reading of a free field at all links of the torus. -/
def rU (K : Construction N ε) (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc) :
    Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N) →L[ℝ] (Lib.Torus.UL Lf → Lie N) :=
  ContinuousLinearMap.pi fun g => if hg : (Lib.Critical.LT K Lc Lf hL).tree g.1 then 0 else
    lp.evalCLM ℝ (fun _ : (Lib.Critical.LT K Lc Lf hL).Fr => Lie N) ∞ ⟨g.1, hg⟩

theorem rU_apply (hL : (Lf : ℕ) = K.b * Lc) (A : Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N)) (g : Lib.Torus.UL Lf) :
    rU K Lc Lf hL A g = (Lib.Critical.LT K Lc Lf hL).extF (⇑A) g.1 := by
  unfold rU
  rw [ContinuousLinearMap.pi_apply]
  by_cases hg : (Lib.Critical.LT K Lc Lf hL).tree g.1
  · rw [dif_pos hg, Lib.Critical.Lat.extF_tree _ _ hg]; rfl
  · rw [dif_neg hg, Lib.Critical.Lat.extF_free _ _ ⟨g.1, hg⟩]; rfl

theorem rU_single (hL : (Lf : ℕ) = K.b * Lc) (e : (Lib.Critical.LT K Lc Lf hL).Fr) (X : Lie N) :
    rU K Lc Lf hL (lp.single ∞ e X) = Lib.Misc.iotaU Lf (atLink e.1 X) := by
  funext g
  rw [rU_apply]
  show _ = (Pi.single e.1 X : Field (Torus Lf) (Lie N)) g.1
  by_cases hg : (Lib.Critical.LT K Lc Lf hL).tree g.1
  · rw [Lib.Critical.Lat.extF_tree _ _ hg, Pi.single_eq_of_ne fun h' => e.2 (by rw [← h']; exact hg)]
  · rw [Lib.Critical.Lat.extF_free _ _ ⟨g.1, hg⟩]
    by_cases h' : g.1 = e.1
    · have : (⟨g.1, hg⟩ : (Lib.Critical.LT K Lc Lf hL).Fr) = e := Subtype.ext h'
      rw [this, lp.single_apply_self, h', Pi.single_eq_same]
    · rw [lp.single_apply_ne (E := fun _ : (Lib.Critical.LT K Lc Lf hL).Fr => Lie N) ∞ e X
        fun h2 => h' (congrArg Subtype.val h2), Pi.single_eq_of_ne h']

theorem tau_T (hL : (Lf : ℕ) = K.b * Lc) (p : Pt (Torus Lf) × Finset (Link ℤ))
    (A : Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N)) :
    (Lib.Critical.latFam K W0.toLocalTerms D.KJ D.CQ (Lib.Critical.LT K Lc Lf hL)).τ (.inl p) (Lib.Critical.jA N (Lib.Critical.LT K Lc Lf hL) A) =
      chart (Lib.Torus.tTerm W0.a Lf p.1 p.2) (Lib.Torus.UL Lf) 1 (rU K Lc Lf hL A) := by
  show W0.a p.2 (fun e => (Lib.Critical.LT K Lc Lf hL).UZ (Lib.Critical.jA N (Lib.Critical.LT K Lc Lf hL) A) ((Lib.Critical.LT K Lc Lf hL).rdW p.1 e)) = _
  rw [Lib.Critical.UZ_jA]
  unfold chart Lib.Torus.tTerm
  congr 1
  funext e
  show expSU _ = expSU (extendZero (Lib.Torus.UL Lf) (rU K Lc Lf hL A) _) * 1
  have h1 : ∀ g : Link (Torus Lf), extendZero (Lib.Torus.UL Lf) (rU K Lc Lf hL A) g =
      (Lib.Critical.LT K Lc Lf hL).extF (⇑A) g := fun g =>
    (dif_pos (Finset.mem_univ g)).trans (rU_apply hL A ⟨g, Finset.mem_univ g⟩)
  rw [mul_one, h1]
  rfl

theorem action_hess_T (hL : (Lf : ℕ) = K.b * Lc) (e e' : (Lib.Critical.LT K Lc Lf hL).Fr) (X Y : Lie N) :
    ∑' p, (Lib.Critical.latFam K W0.toLocalTerms D.KJ D.CQ (Lib.Critical.LT K Lc Lf hL)).D2 (.inl p) 0 (Lib.Critical.ιe ((Lib.Critical.LT K Lc Lf hL).YP N) e' Y)
      (Lib.Critical.ιe ((Lib.Critical.LT K Lc Lf hL).YP N) e X) = perKern Lf Lf W0.kernel e'.1 e.1 * inner ℝ Y X := by
  have hT := Lib.Critical.latFam_good K W0.toLocalTerms D (Lib.Critical.LT K Lc Lf hL)
  have hs := (hT.summable_D2_ιe (Lib.Critical.latFam_decay K W0.toLocalTerms D (Lib.Critical.LT K Lc Lf hL))
    (Lib.Critical.zero_mem D (Lib.Critical.LT K Lc Lf hL)) e e' X Y).comp_injective Sum.inl_injective
  set m : Fin 2 → (Lib.Torus.UL Lf → Lie N) := fun i => Lib.Misc.iotaU Lf ((![atLink e'.1 Y, atLink e.1 X] :
    Fin 2 → Field (Torus Lf) (Lie N)) i)
  have h1 : ∀ p : Pt (Torus Lf) × Finset (Link ℤ),
      (Lib.Critical.latFam K W0.toLocalTerms D.KJ D.CQ (Lib.Critical.LT K Lc Lf hL)).D2 (.inl p) 0 (Lib.Critical.ιe ((Lib.Critical.LT K Lc Lf hL).YP N) e' Y)
        (Lib.Critical.ιe ((Lib.Critical.LT K Lc Lf hL).YP N) e X) =
        iteratedFDeriv ℝ 2 (chart (Lib.Torus.tTerm W0.a Lf p.1 p.2) (Lib.Torus.UL Lf) 1) 0 m := fun p => by
    rw [Lib.Critical.D2_jA (.inl p) (rU K Lc Lf hL) ((Lib.Torus.isCk_tTerm W0.toLocalTerms p.1 p.2 1).of_le
      (WithTop.coe_le_coe.2 le_top)) (tau_T hL p), rU_single, rU_single]
    congr 1
    funext i; fin_cases i <;> rfl
  have h2 : ∀ x : Pt (Torus Lf), Summable fun S : Finset (Link ℤ) =>
      iteratedFDeriv ℝ 2 (chart (Lib.Torus.tTerm W0.a Lf x S) (Lib.Torus.UL Lf) 1) 0 := fun x =>
    Summable.of_norm ((Lib.Torus.torus_series W0.toLocalTerms x 1).2.2 2)
  have h3 : ∀ x : Pt (Torus Lf), ∑' S : Finset (Link ℤ),
      iteratedFDeriv ℝ 2 (chart (Lib.Torus.tTerm W0.a Lf x S) (Lib.Torus.UL Lf) 1) 0 m =
        (∑' S : Finset (Link ℤ), iteratedFDeriv ℝ 2 (chart (Lib.Torus.tTerm W0.a Lf x S) (Lib.Torus.UL Lf) 1) 0) m := fun x =>
    (ContinuousMultilinearMap.tsum_eval (h2 x) m).symm
  rw [← Lib.OneStep.psi_hess_atLink W0.toLocalTerms Lf e'.1 e.1 Y X, Lib.OneStep.psi_iter]
  have h4 := Lib.Torus.iteratedFDeriv_chart_torusSum (L := Lf) W0.toLocalTerms 1 2
  refine Eq.trans ?_ (congrArg (fun G : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => (Lib.Torus.UL Lf → Lie N)) ℝ =>
    G m) h4).symm
  refine (tsum_congr h1).trans ?_
  have hs' : Summable fun p : Pt (Torus Lf) × Finset (Link ℤ) =>
      iteratedFDeriv ℝ 2 (chart (Lib.Torus.tTerm W0.a Lf p.1 p.2) (Lib.Torus.UL Lf) 1) 0 m := hs.congr h1
  refine (Summable.tsum_prod' hs' fun x => ?_).trans ?_
  · exact hs'.comp_injective (Prod.mk_right_injective x)
  · rw [tsum_fintype, _root_.sum_apply]
    exact Finset.sum_congr rfl fun x _ => h3 x

theorem QT_T (hL : (Lf : ℕ) = K.b * Lc) (f : Link (Torus Lc)) (e : (Lib.Critical.LT K Lc Lf hL).Fr) :
    QT K (Lib.Critical.LT K Lc Lf hL) f e = TbT K.params Lc Lf f e.1 := by
  have h1 : (fun g => if (Lib.Critical.LT K Lc Lf hL).rdQ f g = e.1 then (1 : ℝ) else 0) =
      translate (coarseZ K.b (liftPt f.1)) (periodic Lf (Pi.single e.1 (1 : ℝ) : Field (Torus Lf) ℝ)) := by
    funext g
    unfold translate periodic
    rw [Pi.single_apply]
    rfl
  unfold QT
  rw [h1, Lib.Misc.TbarM_translate]
  rfl

theorem sub_lower {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {C : ℝ}
    (hM : ∀ y : ι → ℝ, C * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y)) (s : Finset ι) (x : ι → ℝ) :
    C * ∑ e ∈ s, x e ^ 2 ≤ ∑ e ∈ s, ∑ e' ∈ s, M e e' * (x e * x e') := by
  classical
  have h1 := hM fun e => if e ∈ s then x e else 0
  simp only [dotProduct, Matrix.mulVec] at h1
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
  · congr 1
    rw [← Finset.sum_subset (Finset.subset_univ s) fun e _ he => by simp [he]]
    exact Finset.sum_congr rfl fun e he => by rw [if_pos he, sq]
  · rw [← Finset.sum_subset (Finset.subset_univ s) fun e _ he => by simp [he]]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [if_pos he, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ s) fun e _ he => by simp [he]]
    exact Finset.sum_congr rfl fun e' he' => by rw [if_pos he']; ring

/-- **The flat data on a torus.** -/
theorem flat_T {cf Cf : ℝ} (hF : Fluctuation.PartVI K.params cf Cf W0.kernel) (hL : (Lf : ℕ) = K.b * Lc) :
    FlatData K W0.toLocalTerms D (Lib.Critical.LT K Lc Lf hL) cf (max Cf 1) (max Cf 1)⁻¹
      (fun e e' => stepMatT K.params Lc Lf W0.kernel e' e) (fun e e' => gammaT K.params Lc Lf W0.kernel e'.1 e.1) := by
  obtain ⟨hP, hB, -, -, -, -, -, -, hG, -, -⟩ := hF Lc Lf hL
  have hC : 0 < max Cf 1 := lt_max_of_lt_right one_pos
  set S := stepMatT K.params Lc Lf W0.kernel
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hP.isUnit
  have hg : ∀ e e' : (Lib.Critical.LT K Lc Lf hL).Fr, gammaT K.params Lc Lf W0.kernel e.1 e'.1 = S⁻¹ e e' := fun e e' =>
    dif_pos ⟨e.2, e'.2⟩
  refine ⟨Lib.Critical.gradAt_zero, fun e e' X Y => ?_, fun e e' => ?_, fun e e'' => ?_, fun e e'' => ?_, fun s x => ?_⟩
  · rw [hk_zero (k := fun e e' => perKern Lf Lf W0.kernel e'.1 e.1) (action_hess_T hL)]
    congr 1
    simp only [QT_T]
    rw [tsum_fintype]
    show _ = perKern Lf Lf W0.kernel e'.1 e.1 + ∑ f, TbT K.params Lc Lf f e'.1 * TbT K.params Lc Lf f e.1
    congr 1
    exact Finset.sum_congr rfl fun f _ => mul_comm _ _
  · rw [(Lib.Critical.LT K Lc Lf hL).pdF.symm]
    exact (hG e'.1 e.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [tsum_fintype]
    simp only [hg]
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv S hdet) e'') e
    have h1 := (Matrix.mul_apply.symm.trans h1).trans Matrix.one_apply
    refine ((Finset.sum_congr rfl fun e' _ => mul_comm _ _).trans h1).trans ?_
    exact if_congr eq_comm rfl rfl
  · rw [tsum_fintype]
    simp only [hg]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul S hdet) e'') e
    have h1 := (Matrix.mul_apply.symm.trans h1).trans Matrix.one_apply
    refine ((Finset.sum_congr rfl fun e' _ => mul_comm _ _).trans h1).trans ?_
    exact if_congr eq_comm rfl rfl
  · exact sub_lower (fun y => Lib.Misc.posDef_lower hP hC (fun y => (hB y).2.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))) y) s x

end YMFlow.M2.Proofs.CritField
