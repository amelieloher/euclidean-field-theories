module

public import YMFlow.M2.Proofs.FormalTorus.PU.MG
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc32

/-!
# x.formaltorus, helper: the push-forward of the Gaussian average and of the brackets
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.PU

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {Fi Co Fi' Co' : Type} [DecidableEq Fi] [DecidableEq Co] [DecidableEq Fi'] [DecidableEq Co']

/-- The projection carries the kernels `Γ, J` of `ℤ⁴` to `Γ', J'` of the torus, and `Γe` is `Γ'` read on `ℤ⁴`. -/
structure Proj (qF : Fi → Fi') (qC : Co → Co') (Γ Γe : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Γ' : Fi' → Fi' → ℝ)
    (J' : Fi' → Co' → ℝ) : Prop where
  hΓe : ∀ x y, Γe x y = Γ' (qF x) (qF y)
  hΓ : ∀ x y', ∑' y, pk (qF y = y') (Γ x y) = Γ' (qF x) y'
  hJ : ∀ x c', ∑' c, pk (qC c = c') (J x c) = J' (qF x) c'

variable {qF : Fi → Fi'} {qC : Co → Co'} {pos : Fi ⊕ Co → Pt ℤ} {Γ Γe : Fi → Fi → ℝ} {J : Fi → Co → ℝ}
  {Γ' : Fi' → Fi' → ℝ} {J' : Fi' → Co' → ℝ} {G Ge : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

omit [DecidableEq Fi] [DecidableEq Co] in
theorem summable_of_TS {X : Type} {d : ℕ} {F : (Fin d → X × LieIdx N) → ℝ} {Φ : Lib.Majorant.EK X N d}
    (h : ∀ s, ‖F s‖ₑ ≤ Φ s) (hΦ : Lib.Majorant.TS Φ ≠ ⊤) : Summable F :=
  (Lib.Majorant.summable_abs_of_enorm F Φ h hΦ).of_abs

/-- The rows of `slotTheta` converge absolutely, uniformly. -/
theorem row_theta (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    (u : Fi ⊕ Co) : Summable (slotTheta J ϑ u) ∧ ∑' v, |slotTheta J ϑ u v| ≤ M.toReal := by
  have hb : ∑' v, S u v ≤ M := le_trans (le_of_eq (tsum_congr fun v => by simp)) (hd.hSr u)
  have hb' : ∑' v, S u v ≠ ⊤ := ne_top_of_le_ne_top hd.hM' hb
  have hs := Lib.Majorant.summable_abs_of_enorm (slotTheta J ϑ u) (S u) (hd.hS ϑ hϑ u) hb'
  refine ⟨hs.of_abs, ?_⟩
  calc ∑' v, |slotTheta J ϑ u v| ≤ ∑' v, (S u v).toReal := by
        refine hs.tsum_le_tsum (fun v => ?_) (ENNReal.summable_toReal hb')
        rw [← Real.norm_eq_abs]
        exact (Lib.Majorant.enorm_le_iff_norm_le_toReal (ENNReal.ne_top_of_tsum_ne_top hb' v)).1 (hd.hS ϑ hϑ u v)
    _ = (∑' v, S u v).toReal := (ENNReal.tsum_toReal_eq fun v => ENNReal.ne_top_of_tsum_ne_top hb' v).symm
    _ ≤ M.toReal := ENNReal.toReal_mono hd.hM' hb

omit [DecidableEq Fi] in
theorem slotS_eq [DecidableEq Fi] (J : Fi → Co → ℝ) (u : Fi ⊕ Co) (c : Co) :
    slotS J u c = slotTheta J 0 u (Sum.inr c) := by
  rcases u with x | c' <;> simp [slotS, slotTheta]

theorem row_slotS (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) (u : Fi ⊕ Co) :
    Summable (slotS J u) ∧ ∑' c, |slotS J u c| ≤ M.toReal := by
  obtain ⟨h1, h2⟩ := row_theta hd (ϑ := 0) ⟨le_rfl, zero_le_one⟩ u
  have e : slotS J u = slotTheta J 0 u ∘ Sum.inr := funext fun c => slotS_eq J u c
  rw [e]
  refine ⟨h1.comp_injective Sum.inr_injective, le_trans ?_ h2⟩
  exact tsum_comp_le_tsum_of_inj h1.abs (fun _ => abs_nonneg _) Sum.inr_injective

omit [DecidableEq Fi] [DecidableEq Co] [DecidableEq Fi'] [DecidableEq Co'] in
theorem tsum_pk_single {X : Type} [DecidableEq X] (P : X → Prop) (x : X) (c : ℝ) :
    ∑' y, pk (P y) (if x = y then c else 0) = pk (P x) c := by
  rw [tsum_eq_single x fun y hy => by rw [if_neg (Ne.symm hy), pk_zero], if_pos rfl]

omit [DecidableEq Fi] [DecidableEq Fi'] in
theorem proj_slotS (hp : Proj qF qC Γ Γe J Γ' J') (u : Fi ⊕ Co) (c' : Co') :
    ∑' c, pk (qC c = c') (slotS J u c) = slotS J' (Sum.map qF qC u) c' := by
  rcases u with x | c0
  · exact hp.hJ x c'
  · simp only [slotS, Sum.map_inr]
    rw [tsum_pk_single]
    by_cases h : qC c0 = c' <;> simp [pk, h]

theorem proj_theta (hp : Proj qF qC Γ Γe J Γ' J') (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) (u : Fi ⊕ Co) (v' : Fi' ⊕ Co') :
    ∑' v, pk (Sum.map qF qC v = v') (slotTheta J ϑ u v) = slotTheta J' ϑ (Sum.map qF qC u) v' := by
  have hs := summable_pk (row_theta hd hϑ u).1 fun v => Sum.map qF qC v = v'
  rw [Summable.tsum_sum (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective)]
  rcases v' with x' | c'
  · have h2 : ∀ c : Co, pk (Sum.map qF qC (Sum.inr c) = Sum.inl x') (slotTheta J ϑ u (Sum.inr c)) = 0 :=
      fun c => pk_neg (by simp) _
    simp only [h2, tsum_zero, add_zero]
    rcases u with x | c0
    · simp only [Sum.map_inl, Sum.inl.injEq, slotTheta]
      rw [tsum_pk_single]
      by_cases h : qF x = x' <;> simp [pk, h]
    · simp [slotTheta, pk_zero]
  · have h1 : ∀ x : Fi, pk (Sum.map qF qC (Sum.inl x) = Sum.inr c') (slotTheta J ϑ u (Sum.inl x)) = 0 :=
      fun x => pk_neg (by simp) _
    simp only [h1, tsum_zero, zero_add]
    rcases u with x | c0
    · simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, slotTheta, pk_mul]
      rw [tsum_mul_left, hp.hJ]
    · simp only [Sum.map_inr, Sum.inr.injEq, slotTheta]
      rw [tsum_pk_single]
      by_cases h : qC c0 = c' <;> simp [pk, h]

omit [DecidableEq Fi] [DecidableEq Co] [DecidableEq Fi'] [DecidableEq Co'] in
/-- The substitution of the mixed slots commutes with the push-forward. -/
theorem PA_substSlots {A : Type} [Fintype Fi'] [Fintype Co'] {σ : Fi ⊕ Co → Fi ⊕ Co → ℝ}
    {σ' : Fi' ⊕ Co' → Fi' ⊕ Co' → ℝ} {m : ℝ} (hσ : ∀ u, Summable (σ u)) (hm : ∀ u, ∑' v, |σ u v| ≤ m)
    (hq : ∀ u v', ∑' v, pk (Sum.map qF qC v = v') (σ u v) = σ' (Sum.map qF qC u) v') {d : ℕ}
    {F : A → MKern Fi Co N d} (hF : SA F) :
    PA qF qC (fun a => MKern.substSlots σ (F a)) = MKern.substSlots σ' (PA qF qC F) :=
  (PG_sbs (N := N) (Sum.map qF qC) (Sum.map qF qC) hσ hm hq (F := F) hF).2

omit [DecidableEq Fi] [DecidableEq Fi'] in
/-- The substitution `S_J` commutes with the push-forward. -/
theorem PG_substJ {A : Type} [Fintype Fi'] [Fintype Co'] {m : ℝ} (hσ : ∀ u, Summable (slotS J u))
    (hm : ∀ u, ∑' v, |slotS J u v| ≤ m)
    (hq : ∀ u v', ∑' v, pk (qC v = v') (slotS J u v) = slotS J' (Sum.map qF qC u) v') {d : ℕ}
    {F : A → MKern Fi Co N d} (hF : SA F) :
    (Summable fun p : A × (Fin d → Co × LieIdx N) => MKern.substJ J (F p.1) p.2) ∧
      PG qC (fun a => MKern.substJ J (F a)) = MKern.substJ J' (PA qF qC F) :=
  PG_sbs (N := N) (Sum.map qF qC) qC hσ hm hq (F := F) hF

omit [DecidableEq Fi'] in
/-- The push-forward of `E[f(JB+Z,B)]`. -/
theorem push_gauss [Fintype Fi'] [Fintype Co'] (hp : Proj qF qC Γ Γe J Γ' J')
    (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG)
    {f : MFam Fi Co N} {D : ℕ} (hf : ∀ d, Summable (f d)) (hD : f.DegLE D) (d : ℕ) :
    (Summable (MFam.gaussAvg Γe J f d)) ∧
      PG qC (fun _ : Unit => MFam.gaussAvg Γe J f d) = MFam.gaussAvg Γ' J' (PF qF qC f) d := by
  obtain ⟨h1, h2⟩ := PA_heat qF qC Γe Γ' hp.hΓe (F := fun _ : Unit => f) (fun d => SA_unit (hf d))
    (fun _ => hD) 1 d
  obtain ⟨h3, h4⟩ := PG_substJ (qF := qF) (qC := qC) (fun u => (row_slotS hd u).1) (fun u => (row_slotS hd u).2)
    (proj_slotS hp) h1
  refine ⟨(Equiv.punitProd (Fin d → Co × LieIdx N)).summable_iff.1 h3, h4.trans ?_⟩
  exact congrArg (MKern.substJ J') h2

/-- The sums of the majorants of the brackets over the fine link and the slots. -/
theorem ebr_total (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) {Φ : Lib.Majorant.EF Fi Co N} {D : ℕ} (hΦ : Φ.DegLE D)
    (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (a : ℕ) (α : LieIdx N) :
    ∑' r : Fi × (Fin a → MSlot Fi Co N), Lib.Majorant.ebracket Ge S Φ r.1 α a r.2 ≠ ⊤ := by
  have h2 := Lib.Majorant.BN_le pos le_rfl Ge hd.hg S hd.hSr D Φ hΦ a
  simp only [Lib.Majorant.AN_zero_rate] at h2
  refine ne_top_of_le_ne_top ?_ (le_trans ?_ h2)
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hd.hM') (ENNReal.mul_ne_top (Lib.Majorant.heatC_ne_top D hd.hg')
      (ENNReal.mul_ne_top (by simp) hF))
  · rw [ENNReal.tsum_prod' (f := fun r : Fi × (Fin a → MSlot Fi Co N) => Lib.Majorant.ebracket Ge S Φ r.1 α a r.2),
      ENNReal.tsum_prod' (f := fun q : Fi × LieIdx N => Lib.Majorant.TS (Lib.Majorant.ebracket Ge S Φ q.1 q.2 a))]
    exact ENNReal.tsum_le_tsum fun x =>
      ENNReal.le_tsum (f := fun β => Lib.Majorant.TS (Lib.Majorant.ebracket Ge S Φ x β a)) α

/-- The push-forward of the brackets. -/
theorem push_bracket [Fintype Fi'] [Fintype Co'] [Countable Fi] [Countable Co] (hp : Proj qF qC Γ Γe J Γ' J')
    (hd : Dom pos Γ Γe J G Ge S SJ g smax sJ M mG) {f : MFam Fi Co N} {Φ : Lib.Majorant.EF Fi Co N} {D : ℕ}
    (h : ∀ d s, ‖f d s‖ₑ ≤ Φ d s) (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) (hD : f.DegLE D) (x' : Fi')
    (α : LieIdx N) (d : ℕ) :
    MFam.bracket Γ' J' (PF qF qC f) x' α d = PA qF qC fun x : Ov qF x' => MFam.bracket Γe J f x.1 α d := by
  have hf : ∀ d, Summable (f d) := fun d =>
    summable_of_TS (h d) (ne_top_of_le_ne_top hF (Lib.Majorant.TS_le_FN pos Φ d))
  funext t
  have hinj : Injective fun r : Ov qF x' × (Fin d → MSlot Fi Co N) => (r.1.1, r.2) := fun r r' e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) e.2
  have key := integral_PA qF qC (A := Ov qF x')
    (fun ϑ x => MKern.substSlots (slotTheta J ϑ) (MFam.heat Γe (1 - ϑ ^ 2) (MFam.dfine f x.1 α) d))
    (fun p => Lib.Majorant.ebracket Ge S Φ p.1.1 α d p.2)
    (ne_top_of_le_ne_top (ebr_total hd hΦ hF d α) (ENNReal.tsum_comp_le_tsum_of_injective hinj
      fun r : Fi × (Fin d → MSlot Fi Co N) => Lib.Majorant.ebracket Ge S Φ r.1 α d r.2))
    (fun ϑ hϑ p => Lib.Majorant.subst_le (slotTheta J ϑ) S (hd.hS ϑ hϑ) _ _
      (Lib.Majorant.heat_le Γe Ge hd.hGe (Lib.Misc.one_sub_sq_abs hϑ) _ _ (Lib.Majorant.dfine_le f Φ h p.1.1 α) d) p.2)
    (fun p => (bracket_conds hd _ _ (Lib.Majorant.dfine_le f Φ h p.1.1 α) (Lib.Majorant.edfine_deg Φ D hΦ p.1.1 α)
      (Lib.Majorant.FN_edfine_ne_top pos hΦ hF p.1.1 α) d p.2).1) t
  refine Eq.trans ?_ key.symm
  refine intervalIntegral.integral_congr fun ϑ hϑ => ?_
  rw [Set.uIcc_of_le zero_le_one] at hϑ
  obtain ⟨h1, h2⟩ := PA_heat qF qC Γe Γ' hp.hΓe (F := fun x : Ov qF x' => MFam.dfine f x.1 α)
    (fun e => SA_dfine qF (hf (e + 1)) x' α) (fun x => Lib.Misc.PU.dfine_degLE hD x.1 α) (1 - ϑ ^ 2) d
  have h4 := PA_substSlots (qF := qF) (qC := qC) (fun u => (row_theta hd hϑ u).1)
    (fun u => (row_theta hd hϑ u).2) (proj_theta hp hd hϑ) h1
  have h5 : (fun e => PA qF qC fun x : Ov qF x' => MFam.dfine f x.1 α e) = MFam.dfine (PF qF qC f) x' α :=
    funext fun e => PA_dfine qF qC (hf (e + 1)) x' α
  rw [h5] at h2
  refine (congrFun (Eq.trans h4 ?_) t).symm
  exact congrArg (MKern.substSlots (slotTheta J' ϑ)) h2

end YMFlow.M2.Proofs.FormalTorus.PU
