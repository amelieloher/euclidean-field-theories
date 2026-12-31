module

public import YMFlow.M3.Proofs.Ends.Gh2
public import YMFlow.M3.Proofs.Ends.Nine
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.ends, helper: kernels on the joint links

A kernel on the fine lattice for `X/b²` in fine units, which commutes with the translations by `bℤ⁴` and decays exponentially, is a kernel for `X` in coarse
units (`mag_units`, `exp_units`). A covariant and decaying kernel between the joint sites is a vertex with two slots (`ker_vx`, `kN_vx`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Gaussian (cb Upsilon_fineX magPhase_fineX)

variable {N : ℕ} {b : ℕ} {X : Lie N} {S S' : Type}

section Units

variable {dS eS : SiteData S} {dS' eS' : SiteData S'}

theorem mag_units (hb : 0 < b) (hp : ∀ s, eS.pos s = (b : ℝ)⁻¹ • dS.pos s) (hp' : ∀ s, eS'.pos s = (b : ℝ)⁻¹ • dS'.pos s)
    (hs : ∀ u s, eS.shift u s = dS.shift (coarseZ b u) s) (hs' : ∀ u s, eS'.shift u s = dS'.shift (coarseZ b u) s) {F : TKer N S S'}
    (h : F.CommMagneticBy (fineX b X) (InCoarseZ b) dS dS') : F.CommMagnetic X eS eS' := fun u _ n s s' α β => by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have key : ∀ (t y : ℝ), magPhase X t ((u 0 : ℝ) * ((b : ℝ)⁻¹ * y)) = magPhase (fineX b X) t (((coarseZ b u) 0 : ℝ) * y) := fun t y => by
    unfold magPhase fineX
    rw [YMFlow.Lib.SUChart.adMat_smul, smul_smul]
    congr 2
    simp only [coarseZ]
    push_cast
    field_simp
  have key' : ∀ (t y : ℝ), magPhase X t (-((u 0 : ℝ) * ((b : ℝ)⁻¹ * y))) = magPhase (fineX b X) t (-(((coarseZ b u) 0 : ℝ) * y)) := fun t y => by
    have := key t (-y)
    rw [mul_neg, mul_neg, mul_neg] at this
    exact this
  rw [← h (coarseZ b u) (fun i => dvd_mul_right _ _) n s s' α β]
  refine congrArg _ (funext fun t => ?_)
  rw [hs, hs', hp, hp', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, key, key']

theorem exp_units (hb : 0 < b) (hp : ∀ s, eS.pos s = (b : ℝ)⁻¹ • dS.pos s) (hp' : ∀ s, eS'.pos s = (b : ℝ)⁻¹ • dS'.pos s) {F : TKer N S S'}
    (h : F.ExpDecay (fineX b X) dS dS') : F.ExpDecay X eS eS' := by
  obtain ⟨C, c, hc, h⟩ := h
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨max C 0, c, hc, fun j s s' α β => ?_⟩
  have e : (fun t => F.frame X eS eS' t s s' α β) = fun t => F.frame (fineX b X) dS dS' t s s' α β := funext fun t => by
    unfold TKer.frame
    rw [hp, hp', YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq]
    unfold fineX
    rw [YMFlow.Lib.SUChart.adMat_smul]
    unfold YMFlow.Lib.SUChart.ex YMFlow.Lib.Misc.kU
    rw [smul_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [e]
  refine (h j s s' α β).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))) (le_max_right _ _)
  rw [hp, hp', ← smul_sub]
  exact (enorm4_smul_inv hb _).1

theorem col_units (hb : 0 < b) {F : TKer N S S'} (h : F.CommColourX (fineX b X)) : F.CommColourX X := fun n s s' => by
  have hb' : ((b : ℝ) ^ 2)⁻¹ ≠ 0 := by positivity
  have := h n s s'
  unfold fineX at this
  rw [YMFlow.Lib.SUChart.adMat_smul, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ hb' this

end Units

/-! ## Blocks -/

section Blocks

variable {dS : SiteData S}

theorem col_zero : (0 : TKer N S S').CommColourX X := fun _ _ _ => (mul_zero _).trans (zero_mul _).symm

theorem exp_zero {dS' : SiteData S'} : (0 : TKer N S S').ExpDecay X dS dS' := ⟨0, 1, one_pos, fun j s s' α β => by
  have e : ∀ t, (0 : TKer N S S').frame X dS dS' t s s' α β = 0 := fun t => by simp [TKer.frame, TKer.eval]
  simp [e, taylorCoeff]⟩

theorem mag_jrow {Nf Nc : TKer N S (Link ℤ)} (hf : Nf.CommMagnetic X dS (fineLinkSites b)) (hc : Nc.CommMagnetic X dS linkSites) :
    (TKer.jrow Nf Nc).CommMagnetic X dS (jointLinkSites b) := fun u h n s s' α β => by
  rcases s' with e | e
  · exact hf u h n s e α β
  · exact hc u h n s e α β

theorem col_jrow {Nf Nc : TKer N S (Link ℤ)} (hf : Nf.CommColourX X) (hc : Nc.CommColourX X) : (TKer.jrow Nf Nc).CommColourX X := fun n s s' => by
  rcases s' with e | e
  · exact hf n s e
  · exact hc n s e

theorem exp_mono {C C' c c' d : ℝ} (hC : C ≤ C') (h0 : 0 ≤ C') (hc : c' ≤ c) (hd : 0 ≤ d) : C * Real.exp (-(c * d)) ≤ C' * Real.exp (-(c' * d)) :=
  mul_le_mul hC (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc hd))) (Real.exp_pos _).le h0

theorem exp_jrow {Nf Nc : TKer N S (Link ℤ)} (hf : Nf.ExpDecay X dS (fineLinkSites b)) (hc : Nc.ExpDecay X dS linkSites) :
    (TKer.jrow Nf Nc).ExpDecay X dS (jointLinkSites b) := by
  obtain ⟨C, c, h0, h⟩ := hf
  obtain ⟨C', c', h0', h'⟩ := hc
  refine ⟨max (max C C') 0, min c c', lt_min h0 h0', fun j s s' α β => ?_⟩
  rcases s' with e | e
  · exact (h j s e α β).trans (exp_mono ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _) (min_le_left _ _) (YMFlow.Lib.Misc.enorm4_nonneg _))
  · exact (h' j s e α β).trans (exp_mono ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) (min_le_right _ _) (YMFlow.Lib.Misc.enorm4_nonneg _))

theorem mag_jcol {Af Ac : TKer N (Link ℤ) S} (hf : Af.CommMagnetic X (fineLinkSites b) dS) (hc : Ac.CommMagnetic X linkSites dS) :
    (TKer.jcol Af Ac).CommMagnetic X (jointLinkSites b) dS := fun u h n s s' α β => by
  rcases s with e | e
  · exact hf u h n e s' α β
  · exact hc u h n e s' α β

theorem col_jcol {Af Ac : TKer N (Link ℤ) S} (hf : Af.CommColourX X) (hc : Ac.CommColourX X) : (TKer.jcol Af Ac).CommColourX X := fun n s s' => by
  rcases s with e | e
  · exact hf n e s'
  · exact hc n e s'

theorem exp_jcol {Af Ac : TKer N (Link ℤ) S} (hf : Af.ExpDecay X (fineLinkSites b) dS) (hc : Ac.ExpDecay X linkSites dS) :
    (TKer.jcol Af Ac).ExpDecay X (jointLinkSites b) dS := by
  obtain ⟨C, c, h0, h⟩ := hf
  obtain ⟨C', c', h0', h'⟩ := hc
  refine ⟨max (max C C') 0, min c c', lt_min h0 h0', fun j s s' α β => ?_⟩
  rcases s with e | e
  · exact (h j e s' α β).trans (exp_mono ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _) (min_le_left _ _) (YMFlow.Lib.Misc.enorm4_nonneg _))
  · exact (h' j e s' α β).trans (exp_mono ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) (min_le_right _ _) (YMFlow.Lib.Misc.enorm4_nonneg _))

end Blocks

/-! ## Vertices with two slots -/

/-- A kernel as a function of two labels. -/
@[expose] def kf {T : Type} (F : TKer N T T) (x : Fin 2 → T × LieIdx N) : T3 := tl F.lab (x 0) (x 1)

theorem kf_slots {T : Type} (F : TKer N T T) : kf F = kSlots id id (tl F.lab) := funext fun x =>
  (kSlots_mk Function.injective_id Function.injective_id (tl F.lab) (cfg := x) (s := (x 0).1) (s' := (x 1).1) rfl rfl).symm

theorem ker_vx {T : Type} {dS : SiteData T} (hT : SOk dS) (hE : FinCell dS) {F : TKer N T T} (hM : F.CommMagnetic X dS dS) (hC : F.CommColourX X)
    (hD : F.ExpDecay X dS dS) : Vx X dS (kf F) := by
  obtain ⟨C, c, hc, h⟩ := hD
  have v : VOk X dS fun _ : Unit => kSlots id id (tl F.lab) := vok_kernel (dS := dS) (dS' := dS) (F := fun _ : Unit => F) hT Function.injective_id Function.injective_id
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => hM) (fun _ => hC) ⟨C, c, hc, fun _ => h⟩
  rw [kf_slots]
  exact Vx.of_vok v hT hE

theorem ker_tp {T : Type} {dS : SiteData T} (hT : SOk dS) {F : TKer N T T} (hM : F.CommMagnetic X dS dS) (hC : F.CommColourX X)
    (hP : F.PolyGrowth dS dS) : Tp X dS (kf F) := by
  have v : KOk X dS (kSlots id id (tl F.lab)) := kOk_kernel (dS := dS) (dS' := dS) hT Function.injective_id Function.injective_id
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hM hC hP
  rw [kf_slots]
  exact Tp.of_kok v

theorem ker_rt {T : Type} {F : TKer N T T} (hC : F.CommColourX X) : Rt X (kf F) := fun x s α => by
  rw [kf_slots]
  exact kSlots_rot Function.injective_id Function.injective_id hC x s α

/-- `𝒩` on the joint sites. -/
theorem kN_vx (hb : 0 < b) {Nk : TKer N (Pt ℤ) JLink} (hM : Nk.CommMagnetic X (finePtSites b) (jointLinkSites b)) (hC : Nk.CommColourX X)
    (hD : Nk.ExpDecay X (finePtSites b) (jointLinkSites b)) : Vx X (jointSiteSites b) (kN Nk) := by
  obtain ⟨C, c, hc, h⟩ := hD
  have v : VOk X (jointSiteSites b) fun _ : Unit => kSlots (T := JSite) Sum.inr Sum.inl (tl Nk.lab) :=
    vok_kernel (F := fun _ : Unit => Nk) (sok_jointSite hb) Sum.inr_injective Sum.inl_injective
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => hM) (fun _ => hC) ⟨C, c, hc, fun _ => h⟩
  exact Vx.of_vok v (sok_jointSite hb) (finCell_jointSite hb)

theorem kN_cv (hb : 0 < b) {Nk : TKer N (Pt ℤ) JLink} (hM : Nk.CommMagnetic X (finePtSites b) (jointLinkSites b)) : Cv X (jointSiteSites b) (kN Nk) :=
  fun u s α => kSlots_cv (sok_jointSite hb) Sum.inr_injective Sum.inl_injective (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hM u s α

theorem isWt_jointSite (hb : 0 < b) : IsWt (wS (N := N) (jointSiteSites b)) := by
  refine isWt_of (T := Option (Bool × Dir)) (Sum.elim (Sum.elim (fun e : Link ℤ => e.1) fun f => f.1) id)
    (Sum.elim (Sum.elim (fun e => some (true, e.2)) fun f => some (false, f.2)) fun _ => none) (fun s s' h => ?_) (C := 2 * b) fun s => ?_
  · rcases s with (e | e) | x <;> rcases s' with (e' | e') | x' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, false_and, and_true, true_and, id] at h
    · exact congrArg _ (congrArg _ (Prod.ext h.1 h.2))
    · exact congrArg _ (congrArg _ (Prod.ext h.1 h.2))
    · exact congrArg _ h
  · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rcases s with (e | e) | x
    · have h1 := (enorm4_smul_inv hb (midpt e)).2
      show 1 + enorm4 (ptR e.1) ≤ 2 * b * (1 + enorm4 ((b : ℝ)⁻¹ • midpt e))
      nlinarith [ptR_le_midpt e, YMFlow.Lib.Misc.enorm4_nonneg (midpt e), YMFlow.Lib.Misc.enorm4_nonneg ((b : ℝ)⁻¹ • midpt e)]
    · show 1 + enorm4 (ptR e.1) ≤ 2 * b * (1 + enorm4 (midpt e))
      nlinarith [ptR_le_midpt e, YMFlow.Lib.Misc.enorm4_nonneg (midpt e)]
    · have h1 := (enorm4_smul_inv hb (ptR x)).2
      show 1 + enorm4 (ptR x) ≤ 2 * b * (1 + enorm4 ((b : ℝ)⁻¹ • ptR x))
      nlinarith [YMFlow.Lib.Misc.enorm4_nonneg (ptR x), YMFlow.Lib.Misc.enorm4_nonneg ((b : ℝ)⁻¹ • ptR x)]

end YMFlow.M3.Proofs.Ends
