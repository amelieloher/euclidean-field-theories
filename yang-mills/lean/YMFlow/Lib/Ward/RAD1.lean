module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Ward.Ward11
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.Lib.Ward.PK2
public import YMFlow.Lib.Ward.PK3
public import YMFlow.Lib.Ward.RM1
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.RU1
public import YMFlow.Lib.Ward.RV6
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.RAA1
public import YMFlow.Lib.Ward.RV2

/-!
# YMFlow.Lib.Ward.RAD1

Library subject `Ward`: declarations used by other proofs
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.FRa`
- `YMFlow.M3.Proofs.Ward.JG`
- `YMFlow.M3.Proofs.Ward.Emb`
- `YMFlow.M3.Proofs.Ward.JS`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.Ward.FRa`
section

open scoped Topology
open Filter

namespace YMFlow.Lib.Ward

open YMFlow

variable {N : ℕ} {Ix P : Type} [DecidableEq Ix]

variable {X : Lie N} {dF : SiteData Ix} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {K : P → Finset Ix} {T : P → ℝ → (Ix → Lie N) → ℝ} {τ : ℝ} {sh : Pt ℤ → P → P}

namespace FRA

variable (h : YMFlow.Lib.Ward.FRA X dF supp v K T τ sh)

include h

/-- **Decay**: finite range. -/
theorem actDc : YMFlow.Lib.Ward.ActDc dF (YMFlow.Lib.Ward.PhF T τ) := fun i m Q => by
  have h0 : |(0 : ℝ)| < τ := by rw [abs_zero]; exact h.pos
  set E : Finset Ix := (h.fin i.1).toFinset.biUnion K with hE
  have hf : {l : List (Ix × LieIdx N) | l.length = m ∧ ∀ x ∈ l, x ∈ (E ×ˢ (Finset.univ : Finset (LieIdx N)))}.Finite := by
    refine ((Set.finite_univ (α := Fin m → (E ×ˢ (Finset.univ : Finset (LieIdx N)) : Finset _))).image fun f =>
      List.ofFn fun i => (f i).1).subset fun l hl => ?_
    obtain ⟨hl1, hl2⟩ := hl
    subst hl1
    exact ⟨fun j => ⟨l.get j, hl2 _ (List.get_mem _ _)⟩, trivial, List.ofFn_get l⟩
  obtain ⟨B, hB⟩ := YMFlow.Lib.Taylor.bdd_of_fin (fun l : List (Ix × LieIdx N) => if l.length = m then
    YMFlow.Lib.Ward.n3 (YMFlow.Lib.Ward.tT (YMFlow.Lib.Ward.PhF T τ (i :: l))) * ((l.map fun j => YMFlow.Lib.Ward.dd (dF.pos i.1) (dF.pos j.1)).prod) ^ Q else 0) hf fun l hl => by
      split_ifs with hm
      · have : ∃ x ∈ l, x.1 ∉ E := by
          by_contra q
          push Not at q
          exact hl ⟨hm, fun x hx => Finset.mem_product.2 ⟨q x hx, Finset.mem_univ _⟩⟩
        obtain ⟨x, hx, hxE⟩ := this
        have e : YMFlow.Lib.Ward.tT (YMFlow.Lib.Ward.PhF T τ (i :: l)) = 0 := by
          refine (YMFlow.Lib.Ward.tT_congr (g := fun _ => 0) (h.ev_lt.mono fun t ht => ?_)).trans YMFlow.Lib.Ward.tT_zero
          show YMFlow.Lib.Ward.PhF T τ (i :: l) t = 0
          rw [h.eq_sum i l ht]
          refine Finset.sum_eq_zero fun p hp => h.dD_off p ht _ (a := YMFlow.Lib.Ward.dL x)
            (List.mem_map_of_mem (List.mem_cons_of_mem _ hx)) fun q => hxE (Finset.mem_biUnion.2 ⟨p, hp, q⟩)
        rw [e, YMFlow.Lib.Ward.n3_zero, zero_mul]
      · rfl
  refine ⟨B, fun l hl => ?_⟩
  have := hB l
  rwa [if_pos hl] at this

/-- The derivatives along transformed basis vectors. -/
theorem expand (p : P) {t : ℝ} (ht : |t| < τ) {m : ℕ} (e : Fin m → Ix) (M : Fin m → LieEnd N) (r : Fin m → LieIdx N) :
    YMFlow.Lib.Taylor.dD (T p t) 0 (List.ofFn fun i => (e i, YMFlow.Lib.SUChart.matActLin (M i) (lieBasis N (r i)))) =
      ∑ r' : Fin m → LieIdx N, (∏ i, M i (r' i) (r i)) * YMFlow.Lib.Taylor.dD (T p t) 0 (List.ofFn fun i => (e i, lieBasis N (r' i))) := by
  simp only [YMFlow.Lib.Taylor.dD_ofFn, h.slice_deriv p ht]
  have e1 : (fun i => YMFlow.Lib.Ward.rsK (K p) (YMFlow.Lib.Taylor.atI (e i) (YMFlow.Lib.SUChart.matActLin (M i) (lieBasis N (r i))))) =
      fun i => ∑ β, M i β (r i) • YMFlow.Lib.Ward.rsK (K p) (YMFlow.Lib.Taylor.atI (e i) (lieBasis N β)) := by
    funext i k
    rw [YMFlow.Lib.Ward.matActL_basis, Finset.sum_apply]
    simp only [YMFlow.Lib.Ward.rsK, YMFlow.Lib.Taylor.atI, Pi.smul_apply, Pi.single_apply]
    split_ifs
    · rfl
    · simp
  rw [e1, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

/-- The derivatives at the translated labels. -/
theorem shift_dD (sF : YMFlow.Lib.Ward.SOk dF) (u : Pt ℤ) (p : P) {t : ℝ} (ht : |t| < τ) {m : ℕ} (e : Fin m → Ix) (Y : Fin m → Lie N) :
    YMFlow.Lib.Taylor.dD (T (sh u p) t) 0 (List.ofFn fun i => (dF.shift u (e i), Y i)) =
      YMFlow.Lib.Taylor.dD (T p t) 0 (List.ofFn fun i => (e i, YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (dF.pos (e i))) (Y i))) := by
  obtain ⟨S, hS, hA⟩ := h.cv u p t ht
  rw [YMFlow.Lib.Ward.dD_congr hS hA, YMFlow.Lib.Taylor.dD_ofFn, YMFlow.Lib.Taylor.dD_ofFn]
  have e1 : YMFlow.Lib.Taylor.sliceX (fun A : Ix → Lie N => T p t fun i => YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (dF.pos i)) (A (dF.shift u i))) 0
      (fun i => YMFlow.Lib.Taylor.atI (dF.shift u (e i)) (Y i)) =
        YMFlow.Lib.Taylor.sliceX (T p t) 0 fun i => YMFlow.Lib.Taylor.atI (e i) (YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (dF.pos (e i))) (Y i)) := by
    funext y
    unfold YMFlow.Lib.Taylor.sliceX
    show T p t _ = T p t _
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, YMFlow.Lib.Taylor.atI, Pi.single_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    by_cases q : k = e i
    · rw [if_pos q, if_pos (by rw [q]), q]
    · rw [if_neg q, if_neg fun q' => q ((sF.bij u).1 q'), map_zero]
  rw [e1]

/-- **Covariance.** -/
theorem actCv (sF : YMFlow.Lib.Ward.SOk dF) : YMFlow.Lib.Ward.ActCv X dF (YMFlow.Lib.Ward.PhF T τ) := fun u t i l => by
  obtain ⟨is, hl⟩ : ∃ is : Fin (l.length + 1) → Ix × LieIdx N, i :: l = List.ofFn is :=
    ⟨(i :: l).get, (List.ofFn_get _).symm⟩
  rw [hl, List.map_ofFn, YMFlow.Lib.Ward.ntw_pi]
  by_cases ht : |t| < τ
  · let shE : P ≃ P := ⟨sh u, sh (-u), h.neg u, fun p => by have := h.neg (-u) p; rwa [neg_neg] at this⟩
    unfold YMFlow.Lib.Ward.PhF
    simp only [if_pos ht, List.map_ofFn]
    rw [← shE.tsum_eq]
    have e1 : ∀ p, YMFlow.Lib.Taylor.dD (T (shE p) t) 0 (List.ofFn (YMFlow.Lib.Ward.dL ∘ (fun q : Ix × LieIdx N => (dF.shift u q.1, q.2)) ∘ is)) =
        ∑ r : Fin (l.length + 1) → LieIdx N, (∏ j, YMFlow.Lib.Taylor.phT X t u (dF.pos (is j).1) (r j) (is j).2) *
          YMFlow.Lib.Taylor.dD (T p t) 0 (List.ofFn (YMFlow.Lib.Ward.dL ∘ fun j => ((is j).1, r j))) := fun p =>
      (h.shift_dD sF u p ht (fun j => (is j).1) fun j => lieBasis N (is j).2).trans
        (h.expand p ht (fun j => (is j).1) (fun j => YMFlow.Lib.Taylor.phT X t u (dF.pos (is j).1)) fun j => (is j).2)
    rw [tsum_congr e1, Summable.tsum_finsetSum fun r _ => ?_]
    · exact Finset.sum_congr rfl fun r _ => tsum_mul_left
    · refine Summable.mul_left _ (summable_of_hasFiniteSupport ((h.fin (is 0).1).subset fun p hp => ?_))
      by_contra q
      exact hp (h.dD_off p ht _ (a := YMFlow.Lib.Ward.dL ((is 0).1, r 0)) (List.mem_ofFn.2 ⟨0, rfl⟩) q)
  · unfold YMFlow.Lib.Ward.PhF
    simp only [if_neg ht, mul_zero, Finset.sum_const_zero]

end FRA

end YMFlow.Lib.Ward

end

-- from `YMFlow.M3.Proofs.Ward.JG`
section

open scoped Topology
open Filter

namespace YMFlow.Lib.Ward

open YMFlow

variable {N : ℕ}

/-! ### Covariance -/

theorem gaugeC_joint (H : HaarChart N) {b : ℕ} (hb : 0 < b) (X : Lie N) :
    YMFlow.Lib.Ward.GaugeC X (jointLinkSites b) (finePtSites b) (YMFlow.Lib.Ward.vJ b X) (YMFlow.Lib.Ward.hJ H b X) where
  cv u k x β t := by
    cases k with
    | inl k =>
      have h := (YMFlow.Lib.Ward.gaugeC_one H (fineX b X)).cv (coarseZ b u) k x β t
      filter_upwards [h] with Y hY
      have e := YMFlow.Lib.Ward.phT_fine hb X t u
      simp only [linkSites, ptSites, e] at hY
      exact hY
    | inr k =>
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      by_cases h : YMFlow.Lib.Ward.CoP b x
      · have h2 := (YMFlow.Lib.Ward.coP_add hb x u).2 h
        filter_upwards [(YMFlow.Lib.Ward.gaugeC_one H X).cv u k (YMFlow.Lib.Misc.cellOf b x) β t] with Y hY
        have e : (b : ℝ)⁻¹ • ptR x = ptR (YMFlow.Lib.Misc.cellOf b x) := by
          conv_lhs => rw [← h]
          rw [YMFlow.Lib.Misc.ptR_coarseZ, smul_smul, inv_mul_cancel₀ hb', one_smul]
        show (if YMFlow.Lib.Ward.CoP b (x + coarseZ b u) then YMFlow.Lib.Ward.vL X (YMFlow.Lib.Misc.tl u k) (YMFlow.Lib.Misc.cellOf b (x + coarseZ b u), β) t else fun _ => 0) Y = _
        rw [if_pos h2, YMFlow.Lib.Ward.cellOf_add_coarse hb]
        refine hY.trans (congrArg _ (Finset.sum_congr rfl fun d _ => ?_))
        show YMFlow.Lib.Taylor.phT X t u (ptR (YMFlow.Lib.Misc.cellOf b x)) d β • _ = YMFlow.Lib.Taylor.phT X t u ((b : ℝ)⁻¹ • ptR x) d β •
          (if YMFlow.Lib.Ward.CoP b x then YMFlow.Lib.Ward.vL X k (YMFlow.Lib.Misc.cellOf b x, d) t else fun _ => 0) _
        rw [if_pos h, e]
        rfl
      · have h2 : ¬YMFlow.Lib.Ward.CoP b (x + coarseZ b u) := fun q => h ((YMFlow.Lib.Ward.coP_add hb x u).1 q)
        refine Eventually.of_forall fun Y => ?_
        show (if YMFlow.Lib.Ward.CoP b (x + coarseZ b u) then YMFlow.Lib.Ward.vL X (YMFlow.Lib.Misc.tl u k) (YMFlow.Lib.Misc.cellOf b (x + coarseZ b u), β) t else fun _ => 0) Y =
          YMFlow.Lib.SUChart.matActLin _ (∑ d, _ • (if YMFlow.Lib.Ward.CoP b x then YMFlow.Lib.Ward.vL X k (YMFlow.Lib.Misc.cellOf b x, d) t else fun _ => 0) _)
        simp only [if_neg h, if_neg h2, smul_zero, Finset.sum_const_zero, map_zero]
  ch u k t := by
    cases k with
    | inl k =>
      filter_upwards [(YMFlow.Lib.Ward.gaugeC_one H (fineX b X)).ch (coarseZ b u) k t] with Y hY
      have e := YMFlow.Lib.Ward.phT_fine hb X t u
      simp only [linkSites, e] at hY
      exact hY
    | inr k => exact (YMFlow.Lib.Ward.gaugeC_one H X).ch u k t

theorem finite_sJ {b : ℕ} (k : JLink) : {x | k ∈ YMFlow.Lib.Ward.sJ b x}.Finite := by
  cases k with
  | inl k => exact (YMFlow.Lib.Misc.finite_linksAt k).subset fun x hx => Finset.inl_mem_disjSum.1 hx
  | inr k =>
    refine ((YMFlow.Lib.Misc.finite_linksAt k).image (coarseZ b)).subset fun x hx => ?_
    have h := Finset.inr_mem_disjSum.1 hx
    by_cases q : YMFlow.Lib.Ward.CoP b x
    · rw [if_pos q] at h; exact ⟨YMFlow.Lib.Misc.cellOf b x, h, q⟩
    · rw [if_neg q] at h; simp at h

end YMFlow.Lib.Ward

end

-- from `YMFlow.M3.Proofs.Ward.Emb`
section

open scoped Topology
open Filter

namespace YMFlow.Lib.Ward

open YMFlow

variable {N : ℕ}

theorem allL_map (l : List (FLab N)) : YMFlow.Lib.Ward.AllL (l.map YMFlow.Lib.Ward.inL) := fun i hi => by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi; rfl

theorem emb_map (Φ : List (FLab N) → ℝ → ℝ) (l : List (FLab N)) (t : ℝ) : YMFlow.Lib.Ward.emb Φ (l.map YMFlow.Lib.Ward.inL) t = Φ l t := by
  unfold YMFlow.Lib.Ward.emb
  rw [if_pos (allL_map l), List.map_map]
  congr 1
  exact List.map_id l

theorem vDl_fine (b : ℕ) (X : Lie N) (l : List (FLab N)) (k : FLab N) (φ : GLab N) (t : ℝ) :
    YMFlow.Lib.Ward.vDl (YMFlow.Lib.Ward.vJ b X) (l.map YMFlow.Lib.Ward.inL) (YMFlow.Lib.Ward.inL k) φ t = YMFlow.Lib.Ward.vDl (YMFlow.Lib.Ward.vL (fineX b X)) l k φ t := by
  have := YMFlow.Lib.Ward.dD_fine (fun A : Field ℤ (Lie N) => inner ℝ (lieBasis N k.2) (YMFlow.Lib.Ward.vL (fineX b X) k.1 φ t (A k.1))) (l.map YMFlow.Lib.Ward.dL)
  rw [List.map_map] at this
  unfold YMFlow.Lib.Ward.vDl
  rw [List.map_map]
  exact this

theorem vDl_off {Ix : Type} [DecidableEq Ix] {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
    {h : Ix → ℝ → Lie N → ℝ} (g : YMFlow.Lib.Ward.GaugeV supp v h) {l : List (Ix × LieIdx N)} {k a : Ix × LieIdx N} (ha : a ∈ l)
    (hk : a.1 ≠ k.1) (φ : GLab N) (t : ℝ) : YMFlow.Lib.Ward.vDl v l k φ t = 0 := by
  refine YMFlow.Lib.Ward.dD_indep _ (List.mem_map_of_mem (f := YMFlow.Lib.Ward.dL) ha) (fun A r => ?_) (YMFlow.Lib.Ward.SmL_link (g.cd k.1 φ t k.2 _) k.1 _)
  simp only [Pi.add_apply, Pi.smul_apply, YMFlow.Lib.Taylor.atI, Pi.single_eq_of_ne hk.symm, smul_zero, add_zero]

/-- **The action of the fine field on the joint space.** -/
theorem actOk_emb (H : HaarChart N) (b : ℕ) (X : Lie N) {Φ : List (FLab N) → ℝ → ℝ}
    (h : YMFlow.Lib.Ward.ActOk YMFlow.Lib.Misc.sL (YMFlow.Lib.Ward.vL (fineX b X)) Φ) : YMFlow.Lib.Ward.ActOk (YMFlow.Lib.Ward.sJ b) (YMFlow.Lib.Ward.vJ b X) (YMFlow.Lib.Ward.emb Φ) where
  cd i l := by
    by_cases q : YMFlow.Lib.Ward.AllL (i :: l)
    · rw [show YMFlow.Lib.Ward.emb Φ (i :: l) = Φ (YMFlow.Lib.Ward.toF i :: l.map YMFlow.Lib.Ward.toF) from funext fun t => if_pos q]; exact h.cd _ _
    · rw [show YMFlow.Lib.Ward.emb Φ (i :: l) = fun _ => 0 from funext fun t => if_neg q]; exact contDiffAt_const
  perm {l l'} hp t := by
    unfold YMFlow.Lib.Ward.emb
    have e : YMFlow.Lib.Ward.AllL l ↔ YMFlow.Lib.Ward.AllL l' := ⟨fun q i hi => q i (hp.mem_iff.2 hi), fun q i hi => q i (hp.mem_iff.1 hi)⟩
    by_cases q : YMFlow.Lib.Ward.AllL l
    · rw [if_pos q, if_pos (e.1 q)]; exact h.perm (hp.map YMFlow.Lib.Ward.toF) t
    · rw [if_neg q, if_neg fun q' => q (e.2 q')]
  st k := by
    by_cases q : YMFlow.Lib.Ward.AllL [k]
    · filter_upwards [h.st (YMFlow.Lib.Ward.toF k)] with t ht
      rw [YMFlow.Lib.Ward.emb, if_pos q]; exact ht
    · exact Eventually.of_forall fun t => if_neg q
  hs l φ t := by
    have g := YMFlow.Lib.Ward.gaugeV_joint H b X
    by_cases q : YMFlow.Lib.Ward.AllL l
    · obtain ⟨l', rfl⟩ : ∃ l' : List (FLab N), l = l'.map YMFlow.Lib.Ward.inL := ⟨_, q.eq⟩
      have h1 := h.hs l' φ t
      rw [Finset.sum_product] at h1 ⊢
      unfold YMFlow.Lib.Ward.sJ
      rw [Finset.sum_disjSum, Finset.sum_eq_zero (s := if YMFlow.Lib.Ward.CoP b φ.1 then _ else _), add_zero]
      · refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => ?_).trans h1
        rw [YMFlow.Lib.Ward.split_map, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun pq _ => ?_)
        show YMFlow.Lib.Ward.emb Φ (pq.1.map YMFlow.Lib.Ward.inL ++ [YMFlow.Lib.Ward.inL (k, γ)]) t * YMFlow.Lib.Ward.vDl (YMFlow.Lib.Ward.vJ b X) (pq.2.map YMFlow.Lib.Ward.inL) (YMFlow.Lib.Ward.inL (k, γ)) φ t = _
        rw [vDl_fine, show pq.1.map YMFlow.Lib.Ward.inL ++ [YMFlow.Lib.Ward.inL (k, γ)] = (pq.1 ++ [(k, γ)]).map YMFlow.Lib.Ward.inL by simp, emb_map]
      · intro k _
        refine Finset.sum_eq_zero fun γ _ => ?_
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨pq, _, rfl⟩ := List.mem_map.1 hx
        rw [YMFlow.Lib.Ward.emb_not (fun q => by have := q (.inr k, γ) (by simp); simp at this), zero_mul]
    · refine Finset.sum_eq_zero fun k _ => ?_
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, ha, hra⟩ : ∃ a ∈ l, a.1.isLeft ≠ true := by
        unfold YMFlow.Lib.Ward.AllL at q; push Not at q; exact q
      rcases List.mem_append.1 ((YMFlow.Lib.Graphs.perm_of_mem_split l hpq).mem_iff.2 ha) with h1 | h1
      · rw [YMFlow.Lib.Ward.emb_not (fun q => hra (q a (List.mem_append_left _ h1))), zero_mul]
      · by_cases hk : k.1.isLeft = true
        · rw [vDl_off g h1 (fun e => hra (by rw [e]; exact hk)), mul_zero]
        · rw [YMFlow.Lib.Ward.emb_not (fun q => hk (q k (by simp))), zero_mul]

/-- The nested transformation of the zero function. -/
theorem ntw_zero {Ix : Type} (X : Lie N) (t : ℝ) (u : Pt ℤ) (pos : Ix → Dir → ℝ) (l : List (Ix × LieIdx N))
    {F : List (Ix × LieIdx N) → ℝ} (hF : ∀ l', l'.map Prod.fst = l.map Prod.fst → F l' = 0) : YMFlow.Lib.Ward.ntw X t u pos l F = 0 := by
  induction l generalizing F with
  | nil => exact hF [] rfl
  | cons i l ih =>
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ih fun l' hl' => hF _ (by simp [hl']), mul_zero]

theorem ntw_fine {b : ℕ} (hb : 0 < b) (X : Lie N) (t : ℝ) (u : Pt ℤ) (l : List (FLab N)) (F : List (JLab N) → ℝ) :
    YMFlow.Lib.Ward.ntw X t u (jointLinkSites b).pos (l.map YMFlow.Lib.Ward.inL) F = YMFlow.Lib.Ward.ntw (fineX b X) t (coarseZ b u) midpt l fun l => F (l.map YMFlow.Lib.Ward.inL) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, YMFlow.Lib.Ward.ntw]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih, YMFlow.Lib.Ward.phT_fine hb]
    rfl

theorem actCv_emb {b : ℕ} (hb : 0 < b) (X : Lie N) {Φ : List (FLab N) → ℝ → ℝ} (h : YMFlow.Lib.Ward.ActCv (fineX b X) linkSites Φ) :
    YMFlow.Lib.Ward.ActCv X (jointLinkSites b) (YMFlow.Lib.Ward.emb Φ) := fun u t i l => by
  by_cases q : YMFlow.Lib.Ward.AllL (i :: l)
  · rw [q.eq, ntw_fine hb, List.map_map]
    have e : ((i :: l).map YMFlow.Lib.Ward.toF).map ((fun p : JLab N => ((jointLinkSites b).shift u p.1, p.2)) ∘ YMFlow.Lib.Ward.inL) =
        (((i :: l).map YMFlow.Lib.Ward.toF).map fun p => (linkSites.shift (coarseZ b u) p.1, p.2)).map YMFlow.Lib.Ward.inL := by
      rw [List.map_map, List.map_map, List.map_map]; rfl
    rw [e, emb_map]
    simp only [emb_map]
    exact h (coarseZ b u) t (YMFlow.Lib.Ward.toF i) (l.map YMFlow.Lib.Ward.toF)
  · have hm : ∀ l' : List (JLab N), l'.map Prod.fst = (i :: l).map Prod.fst → ¬YMFlow.Lib.Ward.AllL l' := fun l' hl' q' => q fun x hx => by
      have : x.1 ∈ l'.map Prod.fst := by rw [hl']; exact List.mem_map_of_mem hx
      obtain ⟨y, hy, hxy⟩ := List.mem_map.1 this
      rw [← hxy]; exact q' y hy
    rw [ntw_zero _ _ _ _ _ fun l' hl' => YMFlow.Lib.Ward.emb_not (hm l' hl') t]
    refine YMFlow.Lib.Ward.emb_not (fun q' => q fun x hx => ?_) t
    have := q' _ (List.mem_map_of_mem (f := fun p : JLab N => ((jointLinkSites b).shift u p.1, p.2)) hx)
    obtain ⟨x, a⟩ := x
    cases x with
    | inl e => rfl
    | inr e => simp [jointLinkSites] at this

theorem dd_smul_le {b : ℕ} (hb : 0 < b) (x y : Dir → ℝ) : YMFlow.Lib.Ward.dd ((b : ℝ)⁻¹ • x) ((b : ℝ)⁻¹ • y) ≤ YMFlow.Lib.Ward.dd x y := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg (x - y)
  unfold YMFlow.Lib.Ward.dd
  rw [← smul_sub, YMFlow.Lib.Taylor.enorm4_eq_norm, YMFlow.Lib.Taylor.enorm4_eq_norm, show (WithLp.toLp 2 ((b : ℝ)⁻¹ • (x - y)) : EuclideanSpace ℝ Dir) =
    (b : ℝ)⁻¹ • WithLp.toLp 2 (x - y) from rfl, norm_smul, ← YMFlow.Lib.Taylor.enorm4_eq_norm]
  have : ‖(b : ℝ)⁻¹‖ ≤ 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hb'
  nlinarith

theorem actDc_emb {b : ℕ} (hb : 0 < b) {Φ : List (FLab N) → ℝ → ℝ} (h : YMFlow.Lib.Ward.ActDc linkSites Φ) :
    YMFlow.Lib.Ward.ActDc (jointLinkSites b) (YMFlow.Lib.Ward.emb Φ) := fun i m K => by
  obtain ⟨E, hE⟩ := h (YMFlow.Lib.Ward.toF i) m K
  refine ⟨max E 0, fun l hl => ?_⟩
  by_cases q : YMFlow.Lib.Ward.AllL (i :: l)
  · rw [show YMFlow.Lib.Ward.emb Φ (i :: l) = Φ (YMFlow.Lib.Ward.toF i :: l.map YMFlow.Lib.Ward.toF) from funext fun t => if_pos q]
    refine le_trans ?_ ((hE (l.map YMFlow.Lib.Ward.toF) (by rw [List.length_map, hl])).trans (le_max_left _ _))
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (List.prod_nonneg fun x hx => ?_) ?_ K) (YMFlow.Lib.Ward.n3_nonneg _)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; linarith [YMFlow.Lib.Ward.one_le_dd ((jointLinkSites b).pos i.1) ((jointLinkSites b).pos j.1)]
    · rw [List.map_map]
      refine List.prod_map_le_prod_map₀ _ _ (fun j _ => by
        linarith [YMFlow.Lib.Ward.one_le_dd ((jointLinkSites b).pos i.1) ((jointLinkSites b).pos j.1)]) fun j hj => ?_
      have h1 := q i (by simp)
      have h2 := q j (List.mem_cons_of_mem _ hj)
      obtain ⟨i, a⟩ := i
      obtain ⟨j, a'⟩ := j
      cases i with
      | inr e => simp at h1
      | inl e =>
        cases j with
        | inr e => simp at h2
        | inl e' => exact dd_smul_le hb _ _
  · rw [show YMFlow.Lib.Ward.emb Φ (i :: l) = fun _ => 0 from funext fun t => if_neg q, YMFlow.Lib.Ward.tT_zero, YMFlow.Lib.Ward.n3_zero, zero_mul]
    exact le_max_right _ _

/-! ### Sums of actions -/

theorem ActOk.add {Ix : Type} [DecidableEq Ix] {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
    {Φ Ψ : List (Ix × LieIdx N) → ℝ → ℝ} (h : YMFlow.Lib.Ward.ActOk supp v Φ) (h' : YMFlow.Lib.Ward.ActOk supp v Ψ) :
    YMFlow.Lib.Ward.ActOk supp v fun l t => Φ l t + Ψ l t where
  cd i l := (h.cd i l).add (h'.cd i l)
  perm hp t := congrArg₂ (· + ·) (h.perm hp t) (h'.perm hp t)
  st k := by filter_upwards [h.st k, h'.st k] with t h1 h2; rw [h1, h2, add_zero]
  hs l φ t := by
    have e := congrArg₂ (· + ·) (h.hs l φ t) (h'.hs l φ t)
    rw [← Finset.sum_add_distrib, add_zero] at e
    refine (Finset.sum_congr rfl fun k _ => ?_).trans e
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun pq _ => by ring)

theorem ActDc.add {Ix : Type} {dF : SiteData Ix} {Φ Ψ : List (Ix × LieIdx N) → ℝ → ℝ} (h : YMFlow.Lib.Ward.ActDc dF Φ) (h' : YMFlow.Lib.Ward.ActDc dF Ψ)
    (c : ∀ i l, ContDiffAt ℝ 2 (Φ (i :: l)) 0) (c' : ∀ i l, ContDiffAt ℝ 2 (Ψ (i :: l)) 0) :
    YMFlow.Lib.Ward.ActDc dF fun l t => Φ l t + Ψ l t := fun i m K => by
  obtain ⟨E, hE⟩ := h i m K
  obtain ⟨E', hE'⟩ := h' i m K
  refine ⟨E + E', fun l hl => ?_⟩
  rw [YMFlow.Lib.Ward.tT_add (c i l) (c' i l)]
  refine (mul_le_mul_of_nonneg_right (YMFlow.Lib.Ward.n3_add_le _ _) (pow_nonneg (List.prod_nonneg fun x hx => ?_) K)).trans ?_
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; linarith [YMFlow.Lib.Ward.one_le_dd (dF.pos i.1) (dF.pos j.1)]
  · rw [add_mul]; exact add_le_add (hE l hl) (hE' l hl)

end YMFlow.Lib.Ward

end

-- from `YMFlow.M3.Proofs.Ward.JS`
section

open scoped Topology
open Filter

namespace YMFlow.Lib.Ward

open YMFlow

variable {N : ℕ}

/-! ## The weights and the cells -/

/-! ## The data -/

section Data

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

theorem fsp_joint {τ : ℝ} (hτ : YMFlow.Lib.Ward.CpTau K X τ) (h0 : YMFlow.Lib.Ward.StatEv W0.toLocalTerms (fineX K.b X))
    (h1 : YMFlow.Lib.Ward.StatEv W1.toLocalTerms (fineX K.b X)) : YMFlow.Lib.Ward.FSp X (jointLinkSites K.b) (finePtSites K.b) (YMFlow.Lib.Ward.sJ K.b) (YMFlow.Lib.Ward.vJ K.b X)
      (YMFlow.Lib.Ward.hJ H K.b X) (YMFlow.Lib.Ward.PhJ K X W0 τ) (YMFlow.Lib.Ward.emb (YMFlow.Lib.Ward.PhL W1.toLocalTerms (fineX K.b X))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have g := YMFlow.Lib.Ward.gaugeV_joint H K.b X
  have f := YMFlow.Lib.Ward.fra_cp K X hτ
  have a0 := actOk_emb H K.b X (YMFlow.Lib.Ward.actOk_one W0.toLocalTerms (fineX K.b X) h0)
  have a1 := f.actOk g
  exact {
    g := g
    gt := YMFlow.Lib.Ward.gaugeT_joint H K.b X
    gc := gaugeC_joint H hb X
    a := a0.add a1
    b := actOk_emb H K.b X (YMFlow.Lib.Ward.actOk_one W1.toLocalTerms (fineX K.b X) h1)
    ca := (actCv_emb hb X (YMFlow.Lib.Ward.actCv_one W0.toLocalTerms (fineX K.b X))).add (f.actCv (YMFlow.Lib.Ward.sok_jointLink hb))
    cb := actCv_emb hb X (YMFlow.Lib.Ward.actCv_one W1.toLocalTerms (fineX K.b X))
    da := (actDc_emb hb (YMFlow.Lib.Ward.actDc_one W0.toLocalTerms (fineX K.b X))).add f.actDc a0.cd a1.cd
    db := actDc_emb hb (YMFlow.Lib.Ward.actDc_one W1.toLocalTerms (fineX K.b X))
    sF := YMFlow.Lib.Ward.sok_jointLink hb
    sG := YMFlow.Lib.Ward.sok_finePts hb
    hF := YMFlow.Lib.Ward.isWt_joint hb
    hG := YMFlow.Lib.Resolvent.isWt_finePt hb
    hfin := finite_sJ }

end Data

end YMFlow.Lib.Ward

end
