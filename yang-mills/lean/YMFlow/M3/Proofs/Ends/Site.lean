module

public import YMFlow.M3.Proofs.Ends.SplitErr
public import YMFlow.M3.Proofs.Ends.TadMinus
public import YMFlow.M3.Proofs.Ends.ConvEnds
public import YMFlow.M3.Proofs.Ends.CutWeight
public import YMFlow.Lib.Misc.XQ1

/-!
# l.ends, helper: the joint links, the fine links and the coarse links as sites with a cell; the cutoffs
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ}

theorem stOk_joint {b : ℕ} (hb : 0 < b) : StOk N (jointLinkSites b) (jCellPt b) where
  ok := sok_jointLink hb
  fc := finCell_jointLink hb
  cell :=
    { tr := fun u s => sCellPt_tr hb u (.inl s)
      fin := ((finite_cell hb).preimage Sum.inl_injective.injOn).subset fun _ h => h }
  wt := isWt_joint hb

theorem stOk_link : StOk N linkSites (fun e : Link ℤ => e.1) where
  ok := sok_link
  fc := finCell_link
  cell :=
    { tr := fun _ _ => rfl
      fin := (((Set.finite_singleton (0 : Pt ℤ)).prod (Set.finite_univ (α := Dir)))).subset fun _ h => ⟨h, trivial⟩ }
  wt := isWt_link

theorem stOk_fine {b : ℕ} (hb : 0 < b) : StOk N (fineLinkSites b) (fun e : Link ℤ => jCellPt b (.inl e)) where
  ok := sok_fineLink hb
  fc := YMFlow.Lib.Ward.finCell_fineLink hb
  cell :=
    { tr := fun u s => (stOk_joint (N := N) hb).cell.tr u (.inl s)
      fin := ((stOk_joint (N := N) hb).cell.fin.preimage Sum.inl_injective.injOn).subset fun _ h => h }
  wt := YMFlow.Lib.Resolvent.isWt_fineLink hb

/-! ## The cutoffs -/

section Cut

variable {S : Type} {dS : SiteData S} {χ : ℝ → ℝ}

/-- The centre of three slots (B:294). -/
@[expose] def cen (dS : SiteData S) (s : Fin 3 → S) : Dir → ℝ := (1 / 3 : ℝ) • (dS.pos (s 0) + dS.pos (s 1) + dS.pos (s 2))

/-- The weight of the cubic graph. -/
@[expose] def psi3 (dS : SiteData S) (χ : ℝ → ℝ) (R : ℝ) (s : Fin 3 ⊕ Fin 3 → S) : ℝ :=
  chiR χ R (cen dS (fun r => s (.inl r)) - cen dS fun r => s (.inr r))

/-- The weight of the ghost graph. -/
@[expose] def psi2 (dS : SiteData S) (χ : ℝ → ℝ) (R : ℝ) (s : Fin 2 → S) : ℝ := chiR χ R (dS.pos (s 0) - dS.pos (s 1))

theorem cen_shift (hS : SOk dS) (u : Pt ℤ) (s : Fin 3 → S) : cen dS (fun r => dS.shift u (s r)) = cen dS s + ptR u := by
  simp only [cen, hS.pos]
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem cen_sum (s : Fin 3 → S) : cen dS s = (1 / 3 : ℝ) • ∑ r, dS.pos (s r) := by rw [Fin.sum_univ_three]; rfl

theorem cen_perm (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → S) : cen dS (fun r => s (σ r)) = cen dS s := by
  rw [cen_sum, cen_sum, Equiv.sum_comp σ fun r => dS.pos (s r)]

/-- A slot is not farther from the centre than from the farthest slot. -/
theorem cen_dist (s : Fin 3 → S) (a : Fin 3) : ∃ a', enorm4 (dS.pos (s a) - cen dS s) ≤ enorm4 (dS.pos (s a) - dS.pos (s a')) := by
  obtain ⟨a', -, h⟩ := Finset.exists_max_image Finset.univ (fun a' => enorm4 (dS.pos (s a) - dS.pos (s a'))) ⟨0, Finset.mem_univ _⟩
  refine ⟨a', ?_⟩
  have e : dS.pos (s a) - cen dS s = (1 / 3 : ℝ) • ((dS.pos (s a) - dS.pos (s 0)) + (dS.pos (s a) - dS.pos (s 1)) + (dS.pos (s a) - dS.pos (s 2))) := by
    funext i
    simp only [cen, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, YMFlow.Lib.Misc.enorm4_smul (by norm_num)]
  have h0 := h 0 (Finset.mem_univ _)
  have h1 := h 1 (Finset.mem_univ _)
  have h2 := h 2 (Finset.mem_univ _)
  have t1 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (s a) - dS.pos (s 0) + (dS.pos (s a) - dS.pos (s 1))) (dS.pos (s a) - dS.pos (s 2))
  have t2 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (s a) - dS.pos (s 0)) (dS.pos (s a) - dS.pos (s 1))
  linarith

/-- The range of the weight. -/
theorem psi3_cut (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {s : Fin 3 ⊕ Fin 3 → S} (hs : psi3 dS χ R s ≠ 0) (a b : Fin 3) :
    ∃ a' b', enorm4 (dS.pos (s (.inl a)) - dS.pos (s (.inr b))) ≤
      2 * R + enorm4 (dS.pos (s (.inl a)) - dS.pos (s (.inl a'))) + enorm4 (dS.pos (s (.inr b)) - dS.pos (s (.inr b'))) := by
  obtain ⟨a', ha⟩ := cen_dist (dS := dS) (fun r => s (.inl r)) a
  obtain ⟨b', hb⟩ := cen_dist (dS := dS) (fun r => s (.inr r)) b
  refine ⟨a', b', ?_⟩
  have h0 := YMFlow.Lib.Misc.chiR_supp hχ hR hs
  set x := cen dS fun r => s (.inl r)
  set y := cen dS fun r => s (.inr r)
  have t1 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (s (.inl a)) - x + (x - y)) (y - dS.pos (s (.inr b)))
  have t2 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (s (.inl a)) - x) (x - y)
  rw [show dS.pos (s (.inl a)) - x + (x - y) + (y - dS.pos (s (.inr b))) = dS.pos (s (.inl a)) - dS.pos (s (.inr b)) by abel,
    YMFlow.Lib.Misc.enorm4_sub_comm _ y] at t1
  linarith

theorem cutOk_psi3 (hS : SOk dS) (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) : CutOk dS (psi3 dS χ R) where
  inv u s := by
    unfold psi3
    rw [cen_shift hS, cen_shift hS, add_sub_add_right_eq_sub]
  perm σ s := by
    unfold psi3
    exact congrArg (chiR χ R) (congrArg₂ _ (cen_perm σ fun r => s (.inl r)) (cen_perm σ fun r => s (.inr r)))
  le s := YMFlow.Lib.Misc.chiR_abs hχ R _
  cut := ⟨2 * R, by positivity, fun _ hs a b => psi3_cut hχ hR hs a b⟩

theorem chiR_at_zero (hχ : IsCutoff χ) (R : ℝ) : chiR χ R 0 = 1 := by
  refine hχ.2.2.1 _ ?_ ?_ <;> simp [esq]

theorem cen_le_wg {I : Type} [Fintype I] (g : I → S × LieIdx N) (e : Fin 3 → I) : enorm4 (cen dS fun r => (g (e r)).1) ≤ wg dS g := by
  rw [cen, YMFlow.Lib.Misc.enorm4_smul (by norm_num)]
  have h0 := slot_le_wg (dS := dS) g (e 0)
  have h1 := slot_le_wg (dS := dS) g (e 1)
  have h2 := slot_le_wg (dS := dS) g (e 2)
  have t1 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (g (e 0)).1 + dS.pos (g (e 1)).1) (dS.pos (g (e 2)).1)
  have t2 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (g (e 0)).1) (dS.pos (g (e 1)).1)
  linarith

variable (N dS) in
/-- The weights minus one are at most `C R⁻¹` times a power of the positions. -/
theorem psi_sub_one (hχ : IsCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
    (∀ z : Fin 3 ⊕ Fin 3 → S × LieIdx N, |psi3 dS χ R (fun r => (z r).1) - 1| ≤ C * R⁻¹ * wg dS z ^ 1) ∧
      ∀ z : Fin 2 → S × LieIdx N, |psi2 dS χ R (fun r => (z r).1) - 1| ≤ C * R⁻¹ * wg dS z ^ 1 := by
  obtain ⟨L, hL, h⟩ := YMFlow.Lib.Misc.chiR_sub_le hχ
  refine ⟨L * 2, by positivity, fun R hR => ?_⟩
  have key : ∀ (x y : Dir → ℝ) (w : ℝ), enorm4 x ≤ w → enorm4 y ≤ w → |chiR χ R (x - y) - 1| ≤ L * 2 * R⁻¹ * w ^ 1 := fun x y w hx hy => by
    have h1 := h R hR (x - y) 0
    rw [chiR_at_zero hχ, sub_zero] at h1
    have h2 := YMFlow.Lib.Taylor.enorm4_add_le x (-y)
    rw [YMFlow.Lib.Taylor.enorm4_neg, ← sub_eq_add_neg] at h2
    refine h1.trans ?_
    rw [pow_one, div_eq_mul_inv]
    have : L * enorm4 (x - y) * R⁻¹ ≤ L * (2 * w) * R⁻¹ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hL) (inv_nonneg.2 hR.le)
    linarith [this, show L * (2 * w) * R⁻¹ = L * 2 * R⁻¹ * w by ring]
  refine ⟨fun z => key _ _ _ (cen_le_wg z Sum.inl) (cen_le_wg z Sum.inr), fun z => key _ _ _ ?_ ?_⟩
  · linarith [slot_le_wg (dS := dS) z 0]
  · linarith [slot_le_wg (dS := dS) z 1]

theorem psi2_inv (hS : SOk dS) (R : ℝ) (u : Pt ℤ) (s : Fin 2 → S) : psi2 dS χ R (fun r => dS.shift u (s r)) = psi2 dS χ R s := by
  unfold psi2
  rw [hS.pos, hS.pos, add_sub_add_right_eq_sub]

theorem psi2_le (hχ : IsCutoff χ) (R : ℝ) (s : Fin 2 → S) : |psi2 dS χ R s| ≤ 1 := YMFlow.Lib.Misc.chiR_abs hχ R _

end Cut

end YMFlow.M3.Proofs.Ends
