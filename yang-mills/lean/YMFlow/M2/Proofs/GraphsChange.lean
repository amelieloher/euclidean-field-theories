module

public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Proofs.GraphsChange.Decay
public import YMFlow.M2.Proofs.GraphsChange.Pull
import YMFlow.Lib.Misc.Misc12

/-!
# l.graphs (iii): which input forms enter `G'_{h,l}`, and the linear dependence on `G_{h,l}`


-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.GraphsChange

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

theorem partLower (K : Construction N ε) : GraphsChange.PartLower K := by
  intro H q Kq G G' h l hl hj hG
  have hlow : ∀ i, 1 ≤ i → i < l + 2 * h - 2 → seedZ K H q G' i = seedZ K H q G i := fun i h1 h2 =>
    funext fun d => seedZ_congr K H q fun a b c e => hG _ _ e a (by omega) (Or.inl (by omega))
  have htop : ∀ d, l ≤ d → seedZ K H q G' (l + 2 * h - 2) d = seedZ K H q G (l + 2 * h - 2) d := fun d hd =>
    seedZ_congr K H q fun a b c e => hG _ _ e a (by omega) (Or.inr ⟨by omega, hd⟩)
  have hY : heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G') (l + 2 * h - 2) l =
      heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) (l + 2 * h - 2) l := by
    funext s
    unfold heatOut
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [heatU_congr_top (gammaZ K Kq) hlow htop k l (by omega)]
  unfold GprimeZ
  rw [hY]

/-! ## Part (ii): `G'_{h,l}(G) = J^*(G_{h,l} - G'_{h,l}) + G'_{h,l}(G')` -/

/-- Without basis vectors (`𝔰𝔲(N) = 0`) every form of positive degree is `0`. -/
theorem form_eq_zero_of_isEmpty (hE : IsEmpty (LieIdx N)) {l : ℕ} (hl : 1 ≤ l) (F : Form N l) : F = 0 := by
  funext es
  ext X
  have hX : X ⟨0, hl⟩ = 0 := by
    rw [← (lieBasis N).sum_repr (X ⟨0, hl⟩)]
    simp
  rw [(F es).map_coord_zero ⟨0, hl⟩ hX]
  rfl

/-- The summability of `J^*(A - B)` from that of `J^*A` and `J^*B`. -/
theorem summable_pull_sub {l : ℕ} (J : Kern) (A B : Form N l) (fs : Fin l → Link ℤ)
    (hA : Summable fun es : Fin l → Link ℤ => ‖(∏ s, J (es s) (fs s)) • A es‖)
    (hB : Summable fun es : Fin l → Link ℤ => ‖(∏ s, J (es s) (fs s)) • B es‖) :
    Summable fun es : Fin l → Link ℤ => ‖(∏ s, J (es s) (fs s)) • (A - B) es‖ := by
  refine Summable.of_nonneg_of_le
    (fun _ => norm_nonneg (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _) (fun es => ?_) (hA.add hB)
  rw [Pi.sub_apply, smul_sub]
  exact norm_sub_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _ _

/-- `J^*` is additive on forms with absolutely convergent series. -/
theorem pull_sub {l : ℕ} (J : Kern) (A B : Form N l) (fs : Fin l → Link ℤ)
    (hA : Summable fun es : Fin l → Link ℤ => ‖(∏ s, J (es s) (fs s)) • A es‖)
    (hB : Summable fun es : Fin l → Link ℤ => ‖(∏ s, J (es s) (fs s)) • B es‖) :
    formPullK J (A - B) fs = formPullK J A fs - formPullK J B fs := by
  unfold formPullK
  have hA' := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) hA
  have hB' := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) hB
  rw [← Summable.tsum_sub hA' hB']
  exact tsum_congr fun es => by rw [Pi.sub_apply, smul_sub]

/-- **The coefficient identity**: `G'_{h,l}(G) = J^*(G_{h,l} - G'_{h,l}) + G'_{h,l}(G')` at the coarse slots `s`. Only
`U_{j,0,l} = Sym Y_{j,l}` reads `G_{h,l}`; its seed is the seed of the input `0` plus `(l!)⁻¹` times the fine kernel of
`G_{h,l}`, whose `S_J` is `J^*G_{h,l}`. -/
theorem heatOut_change {K : Construction N ε} (hGB : GraphsBound.Stmt N ε K) {η ν : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hν : 0 < ν) (H : HaarChart N) {q : ℕ} {Kq : Kern} (hK : InClass η ν Kq)
    {G G' : ℕ → (l : ℕ) → Form N l} {h l : ℕ} (hhq : h ≤ q) (hl : 2 ≤ l) (hj : 1 ≤ l + 2 * h - 2)
    (hS : (G h l).IsSymm) (hS' : (G' h l).IsSymm)
    (hsG : ∀ fs : Fin l → Link ℤ, Summable fun es : Fin l → Link ℤ =>
      ‖(∏ s, Kq.jmap K.params (es s) (fs s)) • G h l es‖)
    (hsG' : ∀ fs : Fin l → Link ℤ, Summable fun es : Fin l → Link ℤ =>
      ‖(∏ s, Kq.jmap K.params (es s) (fs s)) • G' h l es‖)
    (hdiff : ∀ h' l', (h' ≠ h ∨ l' ≠ l) → G' h' l' = G h' l') (s : Fin l → Link ℤ × LieIdx N) :
    heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) (l + 2 * h - 2) l s =
      formPullK (Kq.jmap K.params) (G h l - G' h l) (fun i => (s i).1) (fun i => lieBasis N (s i).2) +
        heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G') (l + 2 * h - 2) l s := by
  have hlow : ∀ i, 1 ≤ i → i < l + 2 * h - 2 → seedZ K H q G i = seedZ K H q G' i := fun i h1 h2 =>
    funext fun d => seedZ_congr K H q fun a b c e => (hdiff _ _ (by omega)).symm
  have htop : ∀ d, l + 1 ≤ d → seedZ K H q G (l + 2 * h - 2) d = seedZ K H q G' (l + 2 * h - 2) d :=
    fun d hd => seedZ_congr K H q fun a b c e => (hdiff _ _ (by omega)).symm
  have hrest : ∑ k ∈ Finset.range (heatKmax (l + 2 * h - 2)),
      (heatU (gammaZ K Kq) (seedZ K H q G) (l + 2 * h - 2) (k + 1) l).substJ (jZ K Kq) s =
      ∑ k ∈ Finset.range (heatKmax (l + 2 * h - 2)),
        (heatU (gammaZ K Kq) (seedZ K H q G') (l + 2 * h - 2) (k + 1) l).substJ (jZ K Kq) s :=
    Finset.sum_congr rfl fun k _ => by rw [heatU_congr_top (gammaZ K Kq) hlow htop (k + 1) l (by omega)]
  have hR := subst_heatU_zero hGB hη hη1 hν H q hK (graphsInput_zero q (l + 2 * h - 2) η ν) hj (by omega) s
  have hz : ∀ F : ℕ → (l : ℕ) → Form N l, (F h l).IsSymm → (∀ fs : Fin l → Link ℤ,
      Summable fun es : Fin l → Link ℤ => ‖(∏ s, Kq.jmap K.params (es s) (fs s)) • F h l es‖) →
      (heatU (gammaZ K Kq) (seedZ K H q F) (l + 2 * h - 2) 0 l).substJ (jZ K Kq) s =
        (MKern.sym (seedZ K H q (fun _ _ => 0) (l + 2 * h - 2) l)).substJ (jZ K Kq) s +
          (l.factorial : ℝ)⁻¹ *
            formPullK (Kq.jmap K.params) (F h l) (fun i => (s i).1) (fun i => lieBasis N (s i).2) := by
    intro F hF hFs
    obtain ⟨hFS, hFE⟩ := substJ_fineSlots K Kq (F h l) s (hFs _)
    rw [heatU_zero _ _ _ _ (by omega), substJ_congr_add (jZ K Kq) _ (symSeed_top K H q F hhq hl hF) s hR hFS, hFE]
  unfold heatOut
  rw [Finset.sum_range_succ', Finset.sum_range_succ', hz G hS hsG, hz G' hS' hsG', hrest,
    pull_sub _ _ _ _ (hsG _) (hsG' _), _root_.sub_apply]
  have hc : (l.factorial : ℝ) * (l.factorial : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination
    (formPullK (Kq.jmap K.params) (G h l) (fun i => (s i).1) (fun i => lieBasis N (s i).2) -
      formPullK (Kq.jmap K.params) (G' h l) (fun i => (s i).1) (fun i => lieBasis N (s i).2)) * hc

theorem partLinear (K : Construction N ε) (hGB : GraphsBound.Stmt N ε K) : GraphsChange.PartLinear K := by
  intro η ν hη hη1 hν H q Kq G G' h l hK hhq hl hj hS hS' hN hN' hdiff
  by_cases hE : IsEmpty (LieIdx N)
  · have h0 := form_eq_zero_of_isEmpty hE (l := l) (by omega)
    refine ⟨fun fs => ?_, (h0 _).trans (h0 _).symm⟩
    rw [h0 (G h l - G' h l)]
    refine (summable_zero (α := ℝ)).congr fun es => ?_
    rw [show (0 : Form N l) es = 0 from rfl, smul_zero]
    exact (norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)).symm
  obtain ⟨α⟩ := not_isEmpty_iff.1 hE
  have hJ := jmap_col hGB hη hη1 hν H hK hhq hl hj α
  have hsG := summable_pull (by omega) hν.le (Kq.jmap K.params) hJ (G h l) hN
  have hsG' := summable_pull (by omega) hν.le (Kq.jmap K.params) hJ (G' h l) hN'
  refine ⟨fun fs => summable_pull_sub _ _ _ fs (hsG fs) (hsG' fs), ?_⟩
  funext es
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ => (lieBasis N).toBasis) fun v => ?_
  simp only [ContinuousMultilinearMap.coe_coe, OrthonormalBasis.coe_toBasis, Pi.add_apply,
    _root_.add_apply]
  have hne : ¬ (h = 0 ∧ l ≤ 2) := by omega
  unfold GprimeZ
  rw [if_neg (by omega : l ≠ 0), if_neg hne, if_neg (by omega : l ≠ 0), if_neg hne, Lib.Misc.toForm_basis, Lib.Misc.toForm_basis]
  exact heatOut_change hGB hη hη1 hν H hK hhq hl hj hS hS' hsG hsG' hdiff (fun i => (es i, v i))

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.HeatRec.Stmt N) →
    (_root_.YMFlow.M2.GraphsBound.Stmt N ε K) → _root_.YMFlow.M2.GraphsChange.Stmt N ε K :=
  fun _ _ K _ hGB => ⟨partLower K, partLinear K hGB⟩

end YMFlow.M2.Proofs.GraphsChange
