module
public import YMFlow.M2.Proofs.FormalTorus.FZ.Norm4
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Poly.Poly02
import YMFlow.Lib.Series.Series06

/-!
# x.formaltorus, helper (copied from x.formalz): the domain `FormalConv` of the recursion from finite majorants
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalTorus.FZ

open YMFlow YMFlow.M2 MeasureTheory

variable {N : ℕ} {Fi Co : Type}

variable [DecidableEq Fi] [DecidableEq Co]

/-- The hypotheses on the covariance, the substitutions and their majorants, at the rate `0`. -/
structure Dom (pos : Fi ⊕ Co → Pt ℤ) (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (G Ge : Fi → Fi → ℝ≥0∞)
    (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (SJ : Fi ⊕ Co → Co → ℝ≥0∞) (g smax sJ M mG : ℝ≥0∞) : Prop where
  hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y
  hGe : ∀ x y, ‖Γe x y‖ₑ ≤ Ge x y
  hg : ∀ x y, Ge x y ≤ g
  hg' : g ≠ ⊤
  hS : Lib.Majorant.SlotDom J S
  hsmax : ∀ u v, S u v ≤ smax
  hsmax' : smax ≠ ⊤
  hSJ : ∀ u c, ‖slotS J u c‖ₑ ≤ SJ u c
  hsJ : ∀ u c, SJ u c ≤ sJ
  hsJ' : sJ ≠ ⊤
  hSr : Lib.Majorant.RowBound pos pos 0 S M
  hM : 1 ≤ M
  hM' : M ≠ ⊤
  hGr : Lib.Majorant.RowBound (pos ∘ Sum.inl) (pos ∘ Sum.inl) 0 G mG
  hmG' : mG ≠ ⊤

variable {pos : Fi ⊕ Co → Pt ℤ} {Γ Γe : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {G Ge : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

theorem bracket_conds (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N)
    (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) :
    IntervalIntegrable (fun ϑ => MKern.substSlots (slotTheta J ϑ) (MFam.heat Γe (1 - ϑ ^ 2) P d) s) volume 0 1 ∧
      ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, Summable fun e : Fin d → Fi ⊕ Co =>
        |(∏ k, slotTheta J ϑ (e k) (s k).1) * MFam.heat Γe (1 - ϑ ^ 2) P d (fun k => (e k, (s k).2))| := by
  set U : (Fin d → Fi ⊕ Co) → ℝ≥0∞ := fun e => (∏ k, S (e k) (s k).1) * Lib.Majorant.eheat Ge Φ d (fun k => (e k, (s k).2))
  have hU : ∑' e, U e ≠ ⊤ :=
    Lib.Majorant.esubst_ne_top S hd.hsmax' hd.hsmax _ (Lib.Majorant.TS_eheat_ne_top pos Ge hd.hg hd.hg' hΦ hF d) s
  have hb : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ e : Fin d → Fi ⊕ Co,
      ‖(∏ k, slotTheta J ϑ (e k) (s k).1) * MFam.heat Γe (1 - ϑ ^ 2) P d (fun k => (e k, (s k).2))‖ₑ ≤ U e :=
    fun ϑ hϑ e => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_prod_le_of _ fun k => hd.hS ϑ hϑ _ _)
      (Lib.Majorant.heat_le Γe Ge hd.hGe (Lib.Misc.one_sub_sq_abs hϑ) P Φ h d _)
  refine ⟨?_, fun ϑ hϑ => Lib.Majorant.summable_abs_of_enorm _ U (hb ϑ hϑ) hU⟩
  have hc : ContinuousOn (fun ϑ => ∑' e : Fin d → Fi ⊕ Co,
      (∏ k, slotTheta J ϑ (e k) (s k).1) * MFam.heat Γe (1 - ϑ ^ 2) P d (fun k => (e k, (s k).2)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_tsum (fun e => Continuous.continuousOn ?_) (ENNReal.summable_toReal hU)
      (fun e ϑ hϑ => (Lib.Majorant.enorm_le_iff_norm_le_toReal (ENNReal.ne_top_of_tsum_ne_top hU e)).1 (hb ϑ hϑ e))
    exact (continuous_finsetProd _ fun k _ => Lib.Poly.continuous_slotTheta J _ _).mul
      ((Lib.Majorant.heat_cont Γe Ge hd.hGe P Φ h hΦ d _).comp (by fun_prop))
  exact hc.intervalIntegrable

theorem bsum_ne_top (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (Φ : Lib.Majorant.EF Fi Co N) {D : ℕ} (hΦ : Φ.DegLE D)
    (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (a : ℕ) (s : Fin a → MSlot Fi Co N) :
    ∑' q : Fi × LieIdx N, Lib.Majorant.ebracket Ge S Φ q.1 q.2 a s ≠ ⊤ := by
  have h1 : ∀ q : Fi × LieIdx N, Lib.Majorant.ebracket Ge S Φ q.1 q.2 a s ≤
      Lib.Majorant.AN pos 0 (pdist (pos (Sum.inl q.1)) 0) (Lib.Majorant.ebracket Ge S Φ q.1 q.2 a) := fun q => Lib.Majorant.le_AN pos le_rfl _ _ s
  have h2 := Lib.Majorant.BN_le pos le_rfl Ge hd.hg S hd.hSr D Φ hΦ a
  refine ne_top_of_le_ne_top ?_ ((ENNReal.tsum_le_tsum h1).trans h2)
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hd.hM') (ENNReal.mul_ne_top (Lib.Majorant.heatC_ne_top D hd.hg')
    (ENNReal.mul_ne_top (by simp) hF))

theorem mg_summable (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (Q : MFam Fi Co N) (Ψ : Lib.Majorant.EF Fi Co N)
    (hQ : ∀ d s, ‖Q d s‖ₑ ≤ Ψ d s) {YB : ℝ≥0∞} (hY : Lib.Majorant.YBound pos 0 Ψ YB) (hYB : YB ≠ ⊤) (P : MFam Fi Co N)
    (Φ : Lib.Majorant.EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (d : ℕ)
    (a : Fin (d + 1)) (s : Fin d → MSlot Fi Co N) :
    Summable fun t : Fi × Fi × LieIdx N => |Γ t.1 t.2.1 *
      MFam.bracket Γe J P t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
        MFam.dfine Q t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)| := by
  set sL := splitL (p := a) (p' := d - a) (by omega) s
  set sR := splitR (p := a) (p' := d - a) (by omega) s
  have hGr : ∀ x, ∑' y, G x y ≤ mG := fun x => le_trans (le_of_eq (by simp)) (hd.hGr x)
  refine Lib.Majorant.summable_abs_of_enorm _ (fun t => G t.1 t.2.1 * Lib.Majorant.ebracket Ge S Φ t.1 t.2.2 a sL * YB)
    (fun t => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_mul_le_of (hd.hG _ _) (Lib.Majorant.bracket_le Γe Ge hd.hGe J S hd.hS P Φ h _ _ _ _))
      ((Lib.Majorant.dfine_le Q Ψ hQ _ _ _ _).trans (Lib.Majorant.edfine_le_YB hY _ _ _ _))) ?_
  refine ne_top_of_le_ne_top ?_ (Lib.Series.tsum_triple_le G hGr (fun x α => Lib.Majorant.ebracket Ge S Φ x α a sL) YB)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hd.hmG' (bsum_ne_top hd Φ hΦ hF a sL)) hYB

end YMFlow.M2.Proofs.FormalTorus.FZ
