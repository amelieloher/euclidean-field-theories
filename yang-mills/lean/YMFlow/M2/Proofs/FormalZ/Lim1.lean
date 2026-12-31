module

public import YMFlow.M2.Proofs.FormalZ.Lin2
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formalz, helper: the operations of the recursion are continuous under dominated convergence
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Function Filter

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type}

theorem tendsto_tsum_of_maj {β : Type} (f : ℕ → β → ℝ) (g : β → ℝ) (U : β → ℝ≥0∞) (hU : ∑' k, U k ≠ ⊤)
    (hab : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (g k))) (hb : ∀ n k, ‖f n k‖ₑ ≤ U k) :
    Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (∑' k, g k)) :=
  tendsto_tsum_of_dominated_convergence (bound := fun k => (U k).toReal) (ENNReal.summable_toReal hU) hab
    (Eventually.of_forall fun n k => (Lib.Majorant.enorm_le_iff_norm_le_toReal (ENNReal.ne_top_of_tsum_ne_top hU k)).1
      (hb n k))

theorem tendsto_sym {d : ℕ} (F : ℕ → MKern Fi Co N d) (F' : MKern Fi Co N d)
    (h : ∀ s, Tendsto (fun m => F m s) atTop (𝓝 (F' s))) (s : Fin d → MSlot Fi Co N) :
    Tendsto (fun m => MKern.sym (F m) s) atTop (𝓝 (MKern.sym F' s)) :=
  (tendsto_finsetSum _ fun _ _ => h _).const_mul _

theorem tendsto_dfine (P : ℕ → MFam Fi Co N) (P' : MFam Fi Co N)
    (h : ∀ d s, Tendsto (fun m => P m d s) atTop (𝓝 (P' d s))) (x : Fi) (α : LieIdx N) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) :
    Tendsto (fun m => MFam.dfine (P m) x α d s) atTop (𝓝 (MFam.dfine P' x α d s)) :=
  (tendsto_sym _ _ (h (d + 1)) _).const_mul _

theorem tendsto_lapF (Γs : ℕ → Fi → Fi → ℝ) (Γ' : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞)
    (hG : ∀ m x y, ‖Γs m x y‖ₑ ≤ G x y) {g : ℝ≥0∞} (hg : ∀ x y, G x y ≤ g) (hg' : g ≠ ⊤)
    (hΓ : ∀ x y, Tendsto (fun m => Γs m x y) atTop (𝓝 (Γ' x y))) (A : ℕ → MFam Fi Co N) (A' : MFam Fi Co N)
    (ΦA : Lib.Majorant.EF Fi Co N) (hA : ∀ m d s, ‖A m d s‖ₑ ≤ ΦA d s) (hT : ∀ d, Lib.Majorant.TS (ΦA d) ≠ ⊤)
    (hlim : ∀ d s, Tendsto (fun m => A m d s) atTop (𝓝 (A' d s))) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    Tendsto (fun m => MFam.lapF (Γs m) (A m) d s) atTop (𝓝 (MFam.lapF Γ' A' d s)) := by
  unfold MFam.lapF MKern.lap MKern.trace
  refine Tendsto.const_mul _ (tendsto_tsum_of_maj _ _ (fun t => g * Lib.Majorant.esym (ΦA (d + 2)) (traceArg t s)) ?_
    (fun t => (hΓ _ _).mul (tendsto_sym _ _ (hlim (d + 2)) _))
    (fun m t => Lib.Majorant.enorm_mul_le_of ((hG m _ _).trans (hg _ _)) (Lib.Majorant.msym_le _ _ (hA m (d + 2)) _)))
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hg' (ne_top_of_le_ne_top (ne_top_of_le_ne_top (hT _) (Lib.Majorant.TS_esym_le _))
    (ENNReal.tsum_comp_le_tsum_of_injective (Lib.Majorant.traceArg_inj s) _))

theorem tendsto_iter (Γs : ℕ → Fi → Fi → ℝ) (Γ' : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞)
    (hG : ∀ m x y, ‖Γs m x y‖ₑ ≤ G x y) {g : ℝ≥0∞} (hg : ∀ x y, G x y ≤ g) (hg' : g ≠ ⊤)
    (hΓ : ∀ x y, Tendsto (fun m => Γs m x y) atTop (𝓝 (Γ' x y))) (A : ℕ → MFam Fi Co N) (A' : MFam Fi Co N)
    (ΦA : Lib.Majorant.EF Fi Co N) (hA : ∀ m d s, ‖A m d s‖ₑ ≤ ΦA d s) (hT : ∀ k d, Lib.Majorant.TS (((Lib.Majorant.elapF G)^[k] ΦA) d) ≠ ⊤)
    (hlim : ∀ d s, Tendsto (fun m => A m d s) atTop (𝓝 (A' d s))) :
    ∀ k d s, Tendsto (fun m => ((MFam.lapF (Γs m))^[k] (A m)) d s) atTop (𝓝 (((MFam.lapF Γ')^[k] A') d s))
  | 0 => hlim
  | k + 1 => by
    simp only [iterate_succ_apply']
    exact tendsto_lapF Γs Γ' G hG hg hg' hΓ _ _ _
      (fun m => Lib.Majorant.iterate_lapF_le (Γs m) G (hG m) (A m) ΦA (hA m) k) (hT k)
      (tendsto_iter Γs Γ' G hG hg hg' hΓ A A' ΦA hA hT hlim k)

theorem tendsto_heat (pos : Fi ⊕ Co → Pt ℤ) (Γs : ℕ → Fi → Fi → ℝ) (Γ' : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞)
    (hG : ∀ m x y, ‖Γs m x y‖ₑ ≤ G x y) (hG' : ∀ x y, ‖Γ' x y‖ₑ ≤ G x y) {g : ℝ≥0∞} (hg : ∀ x y, G x y ≤ g)
    (hg' : g ≠ ⊤) (hΓ : ∀ x y, Tendsto (fun m => Γs m x y) atTop (𝓝 (Γ' x y))) (P : ℕ → MFam Fi Co N)
    (P' : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (hP : ∀ m d s, ‖P m d s‖ₑ ≤ Φ d s) (hP' : ∀ d s, ‖P' d s‖ₑ ≤ Φ d s)
    {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hlim : ∀ d s, Tendsto (fun m => P m d s) atTop (𝓝 (P' d s)))
    (t : ℝ) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    Tendsto (fun m => MFam.heat (Γs m) t (P m) d s) atTop (𝓝 (MFam.heat Γ' t P' d s)) := by
  have e : ∀ m, MFam.heat (Γs m) t (P m) d s = ∑ k ∈ Finset.range (D + 1),
      t ^ k / k.factorial * ((MFam.lapF (Γs m))^[k] (P m).symF) d s :=
    fun m => Lib.Majorant.heat_eq_sum (Γs m) G (hG m) (P m) Φ (hP m) hΦ t d s
  simp only [e]
  rw [Lib.Majorant.heat_eq_sum Γ' G hG' P' Φ hP' hΦ t d s]
  refine tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ ?_
  exact tendsto_iter Γs Γ' G hG hg hg' hΓ _ _ (fun d => Lib.Majorant.esym (Φ d))
    (fun m d s => Lib.Majorant.msym_le _ _ (hP m d) s) (Lib.Majorant.TS_iter_ne_top pos G hg hg' hΦ hF)
    (fun d s => tendsto_sym _ _ (hlim d) s) k d s

variable [DecidableEq Fi] [DecidableEq Co]

theorem tendsto_slotTheta (Js : ℕ → Fi → Co → ℝ) (J' : Fi → Co → ℝ)
    (hJ : ∀ x c, Tendsto (fun m => Js m x c) atTop (𝓝 (J' x c))) (ϑ : ℝ) (u v : Fi ⊕ Co) :
    Tendsto (fun m => slotTheta (Js m) ϑ u v) atTop (𝓝 (slotTheta J' ϑ u v)) := by
  rcases u with x | c <;> rcases v with x' | c'
  · exact tendsto_const_nhds
  · exact (hJ x c').const_mul _
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

omit [DecidableEq Fi] in
theorem tendsto_slotS (Js : ℕ → Fi → Co → ℝ) (J' : Fi → Co → ℝ)
    (hJ : ∀ x c, Tendsto (fun m => Js m x c) atTop (𝓝 (J' x c))) (u : Fi ⊕ Co) (c : Co) :
    Tendsto (fun m => slotS (Js m) u c) atTop (𝓝 (slotS J' u c)) := by
  rcases u with x | c'
  · exact hJ x c
  · exact tendsto_const_nhds

theorem tendsto_substSlots (Js : ℕ → Fi → Co → ℝ) (J' : Fi → Co → ℝ)
    (hJ : ∀ x c, Tendsto (fun m => Js m x c) atTop (𝓝 (J' x c))) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞)
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) (hS : ∀ m, Lib.Majorant.SlotDom (Js m) S) {smax : ℝ≥0∞} (hsmax : ∀ u v, S u v ≤ smax)
    (hsmax' : smax ≠ ⊤) {d : ℕ} (H : ℕ → MKern Fi Co N d) (H' : MKern Fi Co N d) (ΦH : Lib.Majorant.EK (Fi ⊕ Co) N d)
    (hH : ∀ m s, ‖H m s‖ₑ ≤ ΦH s) (hT : Lib.Majorant.TS ΦH ≠ ⊤) (hlim : ∀ s, Tendsto (fun m => H m s) atTop (𝓝 (H' s)))
    (s : Fin d → MSlot Fi Co N) :
    Tendsto (fun m => MKern.substSlots (slotTheta (Js m) ϑ) (H m) s) atTop
      (𝓝 (MKern.substSlots (slotTheta J' ϑ) H' s)) := by
  unfold MKern.substSlots
  exact tendsto_tsum_of_maj _ _ (fun e => (∏ k, S (e k) (s k).1) * ΦH (fun k => (e k, (s k).2)))
    (Lib.Majorant.esubst_ne_top S hsmax' hsmax ΦH hT s)
    (fun e => (tendsto_finsetProd _ fun k _ => tendsto_slotTheta Js J' hJ ϑ _ _).mul (hlim _))
    (fun m e => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_prod_le_of _ fun k => hS m ϑ hϑ _ _) (hH m _))

omit [DecidableEq Fi] in
theorem tendsto_substJ (Js : ℕ → Fi → Co → ℝ) (J' : Fi → Co → ℝ)
    (hJ : ∀ x c, Tendsto (fun m => Js m x c) atTop (𝓝 (J' x c))) (SJ : Fi ⊕ Co → Co → ℝ≥0∞)
    (hSJ : ∀ m u c, ‖slotS (Js m) u c‖ₑ ≤ SJ u c) {sJ : ℝ≥0∞} (hsJ : ∀ u c, SJ u c ≤ sJ) (hsJ' : sJ ≠ ⊤)
    {d : ℕ} (H : ℕ → MKern Fi Co N d) (H' : MKern Fi Co N d) (ΦH : Lib.Majorant.EK (Fi ⊕ Co) N d)
    (hH : ∀ m s, ‖H m s‖ₑ ≤ ΦH s) (hT : Lib.Majorant.TS ΦH ≠ ⊤) (hlim : ∀ s, Tendsto (fun m => H m s) atTop (𝓝 (H' s)))
    (s : Fin d → Co × LieIdx N) :
    Tendsto (fun m => MKern.substJ (Js m) (H m) s) atTop (𝓝 (MKern.substJ J' H' s)) := by
  unfold MKern.substJ substTerm
  exact tendsto_tsum_of_maj _ _ (fun e => (∏ k, SJ (e k) (s k).1) * ΦH (fun k => (e k, (s k).2)))
    (Lib.Majorant.esubst_ne_top SJ hsJ' hsJ ΦH hT s)
    (fun e => (tendsto_finsetProd _ fun k _ => tendsto_slotS Js J' hJ _ _).mul (hlim _))
    (fun m e => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_prod_le_of _ fun k => hSJ m _ _) (hH m _))

end YMFlow.M2.Proofs.FormalZ
