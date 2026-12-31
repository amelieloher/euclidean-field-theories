module

public import YMFlow.M2.Proofs.FormalTorus.PU.Step
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04

/-!
# x.formaltorus, helper: the recursion of the torus is the push-forward of the recursion with two covariances

`formalAvgZ Γ' J' Y' j (q_* f) = q_* (formalAvgZPer Γ Γe J Y j f)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.PU

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {Fi Co Fi' Co' : Type} [DecidableEq Fi] [DecidableEq Co] [DecidableEq Fi'] [DecidableEq Co']
variable {qF : Fi → Fi'} {qC : Co → Co'} {pos : Fi ⊕ Co → Pt ℤ} {Γ Γe : Fi → Fi → ℝ} {J : Fi → Co → ℝ}
  {Γ' : Fi' → Fi' → ℝ} {J' : Fi' → Co' → ℝ} {G Ge : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

/-- The vertex polynomial `Y'` of the torus: its derivatives at the links below `y` are the push-forwards of those of
`Y` at `y`. -/
def VProj (qF : Fi → Fi') (qC : Co → Co') (Y : MFam Fi Co N) (Y' : MFam Fi' Co' N) : Prop :=
  ∀ y α d (t : Fin d → MSlot Fi' Co' N), MFam.dfine Y' (qF y) α d t =
    ∑' s : Fin d → MSlot Fi Co N, pk (qt qF qC s = t) (MFam.dfine Y y α d s)

/-- The double sum of `Γ(x, y) ∂_y Y` over `y` and the slots. -/
theorem gY_summable (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) {Y : MFam Fi Co N} {Ψ : Lib.Majorant.EF Fi Co N}
    (hY : ∀ d s, ‖Y d s‖ₑ ≤ Ψ d s) {YB : ℝ≥0∞} (hYB : Lib.Majorant.YBound pos 0 Ψ YB) (hYB' : YB ≠ ⊤) (x : Fi) (α : LieIdx N)
    (d : ℕ) : Summable fun r : Fi × (Fin d → MSlot Fi Co N) => Γ x r.1 * MFam.dfine Y r.1 α d r.2 := by
  refine (Lib.Majorant.summable_abs_of_enorm _ (fun r : Fi × (Fin d → MSlot Fi Co N) => G x r.1 * Lib.Majorant.edfine Ψ r.1 α d r.2)
    (fun r => Lib.Majorant.enorm_mul_le_of (hd.hG _ _) (Lib.Majorant.dfine_le Y Ψ hY _ _ _ _)) ?_).of_abs
  have h1 : ∀ y, ∑' s : Fin d → MSlot Fi Co N, Lib.Majorant.edfine Ψ y α d s ≤ YB := fun y =>
    le_trans (le_of_eq (tsum_congr fun s => by simp)) (hYB d y α)
  have h2 : ∑' y, G x y ≤ mG := le_trans (le_of_eq (by simp)) (hd.hGr x)
  rw [ENNReal.tsum_prod' (f := fun r : Fi × (Fin d → MSlot Fi Co N) => G x r.1 * Lib.Majorant.edfine Ψ r.1 α d r.2)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hd.hmG' hYB') ?_
  calc ∑' y, ∑' s : Fin d → MSlot Fi Co N, G x y * Lib.Majorant.edfine Ψ y α d s ≤ ∑' y, G x y * YB :=
        ENNReal.tsum_le_tsum fun y => by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (h1 y) _
    _ = (∑' y, G x y) * YB := ENNReal.tsum_mul_right
    _ ≤ mG * YB := mul_le_mul_left h2 _

omit [DecidableEq Fi'] [DecidableEq Co'] in
/-- `Σ_{y'} Γ'(q x, y') ∂_{y'}Y' = Σ_y Γ(x, y) q_*(∂_y Y)`. -/
theorem push_gY [Fintype Fi'] (hp : Proj qF qC Γ Γe J Γ' J') (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG)
    {Y : MFam Fi Co N} {Y' : MFam Fi' Co' N} (hV : VProj qF qC Y Y') {Ψ : Lib.Majorant.EF Fi Co N}
    (hY : ∀ d s, ‖Y d s‖ₑ ≤ Ψ d s) {YB : ℝ≥0∞} (hYB : Lib.Majorant.YBound pos 0 Ψ YB) (hYB' : YB ≠ ⊤) (x : Fi) (α : LieIdx N)
    (d : ℕ) (t : Fin d → MSlot Fi' Co' N) :
    ∑ y', Γ' (qF x) y' * MFam.dfine Y' y' α d t =
      ∑' r : Fi × (Fin d → MSlot Fi Co N), pk (qt qF qC r.2 = t) (Γ x r.1 * MFam.dfine Y r.1 α d r.2) := by
  have hGs : Summable fun y => Γ x y := by
    have h2 : ∑' y, G x y ≤ mG := le_trans (le_of_eq (by simp)) (hd.hGr x)
    exact (Lib.Majorant.summable_abs_of_enorm _ (G x) (hd.hG x) (ne_top_of_le_ne_top hd.hmG' h2)).of_abs
  have h1 := psh_pair qF hGs fun y' => MFam.dfine Y' y' α d t
  have h2 := summable_pk (gY_summable hd hY hYB hYB' x α d) fun r => qt qF qC r.2 = t
  refine Eq.trans (Finset.sum_congr rfl fun y' _ => ?_) (h1.trans ?_)
  · rw [hp.hΓ, mul_comm]
  · rw [Summable.tsum_prod h2]
    refine tsum_congr fun y => ?_
    simp only [pk_mul]
    rw [tsum_mul_left, hV, mul_comm]

/-- The triple sums of `𝓜` together with the sum over the slots converge absolutely. -/
theorem mg_total (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) {Y : MFam Fi Co N} {Ψ : Lib.Majorant.EF Fi Co N}
    (hY : ∀ d s, ‖Y d s‖ₑ ≤ Ψ d s) {YB : ℝ≥0∞} (hYB : Lib.Majorant.YBound pos 0 Ψ YB) (hYB' : YB ≠ ⊤) {f : MFam Fi Co N}
    {Φ : Lib.Majorant.EF Fi Co N} {D : ℕ} (h : ∀ d s, ‖f d s‖ₑ ≤ Φ d s) (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (d : ℕ)
    (a : Fin (d + 1)) : Summable fun r : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N) =>
      Γ r.1.1 r.1.2.1 * MFam.bracket Γe J f r.1.1 r.1.2.2 a (splitL (p := a) (p' := d - a) (by omega) r.2) *
        MFam.dfine Y r.1.2.1 r.1.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) r.2) := by
  refine (Lib.Majorant.summable_abs_of_enorm _ (fun r : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N) =>
    G r.1.1 r.1.2.1 * Lib.Majorant.ebracket Ge S Φ r.1.1 r.1.2.2 a (splitL (p := a) (p' := d - a) (by omega) r.2) *
      Lib.Majorant.edfine Ψ r.1.2.1 r.1.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) r.2))
    (fun r => Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_mul_le_of (hd.hG _ _) (Lib.Majorant.bracket_le Γe Ge hd.hGe J S hd.hS f Φ h _ _ _ _))
      (Lib.Majorant.dfine_le Y Ψ hY _ _ _ _)) ?_).of_abs
  have h1 := Lib.Majorant.AN_ejoin_le pos le_rfl G hd.hGr (Lib.Majorant.ebracket Ge S Φ) Ψ hYB d
  rw [Lib.Majorant.AN_zero_rate] at h1
  have h2 : ∑ a : Fin (d + 1), (∑' q : Fi × LieIdx N,
      Lib.Majorant.AN pos 0 (pdist (pos (Sum.inl q.1)) 0) (Lib.Majorant.ebracket Ge S Φ q.1 q.2 a)) * mG * YB ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun a _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hd.hM') (ENNReal.mul_ne_top (Lib.Majorant.heatC_ne_top D hd.hg')
        (ENNReal.mul_ne_top (by simp) hF))) (Lib.Majorant.BN_le pos le_rfl Ge hd.hg S hd.hSr D Φ hΦ a)) hd.hmG') hYB'
  refine ne_top_of_le_ne_top h2 (le_trans ?_ h1)
  rw [← (Equiv.prodComm (Fin d → MSlot Fi Co N) (Fi × Fi × LieIdx N)).tsum_eq, ENNReal.tsum_prod']
  exact ENNReal.tsum_le_tsum fun s => Finset.single_le_sum
    (f := fun a : Fin (d + 1) => ∑' t : Fi × Fi × LieIdx N, G t.1 t.2.1 * Lib.Majorant.ebracket Ge S Φ t.1 t.2.2 a
      (splitL (p := a) (p' := d - a) (by omega) s) * Lib.Majorant.edfine Ψ t.2.1 t.2.2 (d - a)
        (splitR (p := a) (p' := d - a) (by omega) s)) (fun _ _ => zero_le) (Finset.mem_univ a)

/-- `𝓜_{Y'}(q_* f) = q_*(𝓜_Y f)`. -/
theorem push_MG [Fintype Fi'] [Fintype Co'] [Countable Fi] [Countable Co] (hp : Proj qF qC Γ Γe J Γ' J')
    (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) {Y : MFam Fi Co N} {Y' : MFam Fi' Co' N}
    (hV : VProj qF qC Y Y') {Ψ : Lib.Majorant.EF Fi Co N} (hY : ∀ d s, ‖Y d s‖ₑ ≤ Ψ d s) {YB : ℝ≥0∞}
    (hYB : Lib.Majorant.YBound pos 0 Ψ YB) (hYB' : YB ≠ ⊤) {f : MFam Fi Co N} {Φ : Lib.Majorant.EF Fi Co N} {D : ℕ}
    (h : ∀ d s, ‖f d s‖ₑ ≤ Φ d s) (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hD : f.DegLE D) :
    MFam.MG Γ' J' Y' (PF qF qC f) = PF qF qC (mgPer Γ Γe J Y f) := by
  funext d
  have hT := mg_total hd hY hYB hYB' h hΦ hF d
  have hTs : ∀ a : Fin (d + 1), Summable fun s : Fin d → MSlot Fi Co N => ∑' w : Fi × Fi × LieIdx N,
      Γ w.1 w.2.1 * MFam.bracket Γe J f w.1 w.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
        MFam.dfine Y w.2.1 w.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s) := fun a =>
    ((Equiv.prodComm _ _).summable_iff.2 (hT a)).prod
  have hpre := summable_sum (s := Finset.univ) fun a _ => hTs a
  unfold PF mgPer
  rw [PA_sym qF qC (SA_unit hpre)]
  refine congrArg MKern.sym (funext fun t => ?_)
  rw [PA_unit]
  simp only [pk_sum]
  rw [Summable.tsum_finsetSum fun a _ => summable_pk (hTs a) _]
  refine Finset.sum_congr rfl fun a _ => Eq.symm ?_
  refine join_push qF qC (p := a) (p' := d - a) (by omega) Γ Γ' (fun x α => MFam.bracket Γe J f x α a)
    (fun y α => MFam.dfine Y y α (d - a)) (fun x' α => MFam.bracket Γ' J' (PF qF qC f) x' α a)
    (fun y' α => MFam.dfine Y' y' α (d - a)) (hT a) (fun α => ?_) (fun x' α => push_bracket hp hd h hΦ hF hD x' α a)
    (fun x α t' => push_gY hp hd hV hY hYB hYB' x α (d - a) t') t
  exact (Lib.Majorant.summable_abs_of_enorm _ _ (fun r => Lib.Majorant.bracket_le Γe Ge hd.hGe J S hd.hS f Φ h _ _ _ _)
    (ebr_total hd hΦ hF a α)).of_abs

/-- **The recursion of the torus is the push-forward of the recursion with two covariances.** -/
theorem push_avg [Fintype Fi'] [Fintype Co'] [Countable Fi] [Countable Co] (hp : Proj qF qC Γ Γe J Γ' J')
    (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (Y : ℕ → MFam Fi Co N) (Y' : ℕ → MFam Fi' Co' N)
    (hV : ∀ i, VProj qF qC (Y (i + 1)) (Y' (i + 1))) (Ψ : ℕ → Lib.Majorant.EF Fi Co N) (hYΨ : ∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s)
    {YB : ℝ≥0∞} (hYB : YB ≠ ⊤) :
    ∀ j, (∀ i, i + 1 ≤ j → (Ψ (i + 1)).DegLE (i + 3) ∧ Lib.Majorant.YBound pos 0 (Ψ (i + 1)) YB) →
      ∀ (f : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (D : ℕ), (∀ d s, ‖f d s‖ₑ ≤ Φ d s) → Φ.DegLE D → Lib.Majorant.FN pos 0 Φ ≠ ⊤ →
        ∀ d, Summable (formalAvgZPer Γ Γe J Y j f d) ∧
          PG qC (fun _ : Unit => formalAvgZPer Γ Γe J Y j f d) = formalAvgZ Γ' J' Y' j (PF qF qC f) d := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hΨ f Φ D h hΦ hF d
  have hD : f.DegLE D := fun e he => funext fun s => by
    have := h e s
    rw [hΦ e he, Pi.zero_apply, nonpos_iff_eq_zero, enorm_eq_zero] at this
    exact this
  rcases j with _ | j
  · rw [avgPer_zero, formalAvgZ]
    exact push_gauss hp hd (fun e => summable_of_TS (h e) (ne_top_of_le_ne_top hF (Lib.Majorant.TS_le_FN pos Φ e))) hD d
  · have key : ∀ i : Fin (j + 1), _ := fun i =>
      ih (j - i) (by omega) (fun i' hi' => hΨ i' (by omega)) (mgPer Γ Γe J (Y (i + 1)) f)
        (eMG G Ge S (Ψ (i + 1)) Φ) (D + i + 1)
        (fun d s => MG_le Γ Γe G Ge hd.hG hd.hGe J S hd.hS (Y (i + 1)) f (Ψ (i + 1)) Φ (hYΨ _) h d s)
        (eMG_deg G Ge S _ Φ D i hΦ (hΨ i (by omega)).1)
        (eMG_FN_ne_top hd (hΨ i (by omega)).2 hYB hΦ (hΨ i (by omega)).1 hF) d
    have e : formalAvgZPer Γ Γe J Y (j + 1) f d = fun s =>
        -∑ i : Fin (j + 1), formalAvgZPer Γ Γe J Y (j - i) (mgPer Γ Γe J (Y (i + 1)) f) d s :=
      funext fun s => avgPer_succ Γ Γe J Y j f d s
    rw [e]
    refine ⟨(summable_sum fun i _ => (key i).1).neg, funext fun t => ?_⟩
    rw [formalAvgZ]
    have hs : ∀ i : Fin (j + 1), Summable fun p : Unit × (Fin d → Co × LieIdx N) =>
        pk ((fun k => (qC (p.2 k).1, (p.2 k).2)) = t)
          (formalAvgZPer Γ Γe J Y (j - i) (mgPer Γ Γe J (Y (i + 1)) f) d p.2) := fun i =>
      summable_pk ((Equiv.punitProd (Fin d → Co × LieIdx N)).summable_iff.2 (key i).1) _
    have hn : ∀ (P : Prop) (x : ℝ), pk P (-x) = -pk P x := fun P x => by
      rw [← neg_one_mul, pk_mul, neg_one_mul]
    unfold PG
    simp only [hn, pk_sum]
    rw [tsum_neg, Summable.tsum_finsetSum fun i _ => hs i]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [push_MG hp hd (hV i) (hYΨ _) (hΨ i (by omega)).2 hYB h hΦ hF hD]
    exact congrFun (key i).2 t

end YMFlow.M2.Proofs.FormalTorus.PU
