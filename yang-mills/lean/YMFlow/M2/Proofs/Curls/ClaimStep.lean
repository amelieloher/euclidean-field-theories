module

public import YMFlow.M2.Proofs.Curls.Claim

/-!
# l.curls: the step of the claim (06:405-415)

For `m + 2` slots (the paper's `n`), the slot `0` is the paper's slot `1` and the last slot the paper's
slot `n`. `c1 = Q_{last←0} u`, `c2 = ∂_0 c1`, `c3 = Q_{last←0} c2`, `v = S1 c3` (the restriction to
`k_1 = 0`), `v'` from the induction hypothesis, `c5 = c3 - ∂_last (ins v')`, `c6 = Q_{0←last} c5`, and the
result `c1 - ∂_last c6`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- The hypotheses of the claim on a chain of `n + 1` slots, of degree `d` in the last slot. -/
def InC {n : ℕ} (u : Ch (n + 1)) (d : ℕ) : Prop :=
  Good u ∧ (∀ s, bdS s u = 0) ∧ (∀ s, s ≠ Fin.last n → DegSupp u s 1) ∧ DegSupp u (Fin.last n) d

/-- The conclusion of the claim: `∂_last w = u`, `w` closed in the other slots, with the degrees. -/
def OutC {n : ℕ} (w u : Ch (n + 1)) (d : ℕ) : Prop :=
  bdS (Fin.last n) w = u ∧ (∀ s, s ≠ Fin.last n → bdS s w = 0) ∧
    (∀ s, s ≠ Fin.last n → DegSupp w s 1) ∧ DegSupp w (Fin.last n) (d + 1)

theorem zero_ne_last (m : ℕ) : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
  simp [Fin.ext_iff]

/-- `u_3` as an operator. -/
def U3G (m : ℕ) : GOp (m + 2) (m + 2) :=
  (QsG (zero_ne_last m).symm).comp ((bdSG (zero_ne_last m)).comp (QsG (zero_ne_last m).symm) 0) 0

/-- The step of the claim, as an operator, from the operator of the induction hypothesis. -/
def stepG {m : ℕ} (V : GOp (m + 1) (m + 1)) : GOp (m + 2) (m + 2) :=
  GOp.sub (QsG (zero_ne_last m).symm) ((bdSG (zero_ne_last m).symm).comp ((QsG (zero_ne_last m)).comp
    (GOp.sub (U3G m) ((bdSG (zero_ne_last m).symm).comp
      ((insG m).comp (V.comp ((S1G m).comp (U3G m) 0) 0) 0) 0)) 0) 0)

/-- `u_1`. -/
def c1 {m : ℕ} (u : Ch (m + 2)) : Ch (m + 2) := Qs (Fin.last (m + 1)) 0 u

/-- `u_2`. -/
def c2 {m : ℕ} (u : Ch (m + 2)) : Ch (m + 2) := bdS 0 (c1 u)

/-- `u_3`. -/
def c3 {m : ℕ} (u : Ch (m + 2)) : Ch (m + 2) := Qs (Fin.last (m + 1)) 0 (c2 u)

theorem GOp.sub_T {n m : ℕ} (A B : GOp n m) (u : Ch n) : (A.sub B).T u = A.T u - B.T u := rfl

theorem GOp.comp_T {n m k : ℕ} (B : GOp m k) (A : GOp n m) (l : Fin m) (u : Ch n) :
    (B.comp A l).T u = B.T (A.T u) := rfl

theorem U3G_T {m : ℕ} (u : Ch (m + 2)) : (U3G m).T u = c3 u := rfl

/-- `u_5`. -/
def c5 {m : ℕ} (u : Ch (m + 2)) (v' : Ch (m + 1)) : Ch (m + 2) :=
  c3 u - bdS (Fin.last (m + 1)) (ins v')

theorem stepG_T {m : ℕ} (V : GOp (m + 1) (m + 1)) (u : Ch (m + 2)) :
    (stepG V).T u = c1 u - bdS (Fin.last (m + 1)) (Qs 0 (Fin.last (m + 1)) (c5 u (V.T (S1 (c3 u))))) := by
  simp only [stepG, GOp.sub_T, GOp.comp_T, U3G_T]
  rfl

theorem good_c1 {m : ℕ} {u : Ch (m + 2)} (hu : Good u) : Good (c1 u) :=
  (QsG (zero_ne_last m).symm).good u hu

theorem good_c2 {m : ℕ} {u : Ch (m + 2)} (hu : Good u) : Good (c2 u) :=
  (bdSG (zero_ne_last m)).good _ (good_c1 hu)

theorem good_c3 {m : ℕ} {u : Ch (m + 2)} (hu : Good u) : Good (c3 u) :=
  (QsG (zero_ne_last m).symm).good _ (good_c2 hu)

theorem good_c5 {m : ℕ} {u : Ch (m + 2)} (hu : Good u) {v' : Ch (m + 1)} (hv : Good v') :
    Good (c5 u v') :=
  good_sub (good_c3 hu) ((bdSG (zero_ne_last m).symm).good _ ((insG m).good _ hv))

theorem bdS_Qs_comm {n : ℕ} {r s t : Fin n} (hrs : r ≠ s) (hrt : r ≠ t) (u : Ch n) :
    bdS r (Qs s t u) = Qs s t (bdS r u) :=
  bdS_lift_comm Qh hrs hrt u

/-- One homotopy in the last slot, centred at the slot `0`. -/
theorem qL_facts {m d : ℕ} {u : Ch (m + 2)} (hu : Good u) (hc : bdS (Fin.last (m + 1)) u = 0)
    (hm : ∀ s, s ≠ 0 → s ≠ Fin.last (m + 1) → bdS s u = 0) (hd : DegSupp u (Fin.last (m + 1)) d)
    (hd1 : 1 ≤ d) :
    bdS (Fin.last (m + 1)) (Qs (Fin.last (m + 1)) 0 u) = u ∧
      (∀ s, s ≠ 0 → s ≠ Fin.last (m + 1) → bdS s (Qs (Fin.last (m + 1)) 0 u) = 0) ∧
      DegSupp (Qs (Fin.last (m + 1)) 0 u) (Fin.last (m + 1)) (d + 1) ∧
      (∀ s e, s ≠ Fin.last (m + 1) → DegSupp u s e → DegSupp (Qs (Fin.last (m + 1)) 0 u) s e) := by
  have hL := (zero_ne_last m).symm
  refine ⟨bdS_Qs_closed hL (good_slSum hu (zero_ne_last m)) hc hd hd1, fun s h0 hs => ?_,
    degSupp_Qs 0 hd, fun s e hs he => degSupp_lift_ne Qh hs 0 he⟩
  rw [bdS_Qs_comm hs h0, hm s h0 hs, map_zero]

/-- The facts on `u_1`, `u_2`, `u_3`. -/
theorem stageA {m d : ℕ} {u : Ch (m + 2)} (hu : InC u d) (hd1 : 1 ≤ d) :
    bdS (Fin.last (m + 1)) (c1 u) = u ∧
      (∀ s, s ≠ 0 → s ≠ Fin.last (m + 1) → bdS s (c1 u) = 0) ∧
      DegSupp (c1 u) (Fin.last (m + 1)) (d + 1) ∧
      (∀ s, s ≠ Fin.last (m + 1) → DegSupp (c1 u) s 1) ∧
      bdS (Fin.last (m + 1)) (c3 u) = c2 u ∧
      (∀ s, s ≠ 0 → s ≠ Fin.last (m + 1) → bdS s (c3 u) = 0) ∧
      DegSupp (c3 u) (Fin.last (m + 1)) (d + 2) ∧ DegSupp (c3 u) 0 0 ∧
      (∀ s, s ≠ 0 → s ≠ Fin.last (m + 1) → DegSupp (c3 u) s 1) := by
  obtain ⟨hg, hc, h1, hd⟩ := hu
  have h0L := zero_ne_last m
  obtain ⟨e1, m1, d1, d1'⟩ := qL_facts hg (hc _) (fun s _ _ => hc s) hd hd1
  have hc2L : bdS (Fin.last (m + 1)) (c2 u) = 0 := by
    simp only [c2]; rw [bdS_comm h0L.symm, c1, e1, hc 0]
  have hc2m : ∀ s, s ≠ 0 → s ≠ Fin.last (m + 1) → bdS s (c2 u) = 0 := by
    intro s h0 hs
    simp only [c2]; rw [bdS_comm h0, c1, m1 s h0 hs, map_zero]
  have hd2 : DegSupp (c2 u) (Fin.last (m + 1)) (d + 1) := degSupp_bdS_ne h0L.symm d1
  obtain ⟨e3, m3, d3, d3'⟩ := qL_facts (good_c2 hg) hc2L hc2m hd2
    (by omega)
  refine ⟨e1, m1, d1, fun s hs => d1' s 1 hs (h1 s hs), e3, m3, d3,
    d3' 0 0 h0L (degSupp_bdS (d1' 0 1 h0L (h1 0 h0L))), fun s h0 hs => d3' s 1 hs ?_⟩
  exact degSupp_bdS_ne h0 (d1' s 1 hs (h1 s hs))

theorem last_succ (m : ℕ) : (Fin.last m).succ = Fin.last (m + 1) := rfl

theorem succ_ne_last {m : ℕ} {r : Fin (m + 1)} (hr : r ≠ Fin.last m) : r.succ ≠ Fin.last (m + 1) := by
  rw [← last_succ]; exact fun h => hr (Fin.succ_injective _ h)

/-- The hypotheses of the claim for `v = S1 u_3`. -/
theorem stageB {m d : ℕ} {u : Ch (m + 2)} (hu : InC u d) (hd1 : 1 ≤ d) : InC (S1 (c3 u)) (d + 2) := by
  obtain ⟨_, m1, _, _, e3, m3, d3, _, d3'⟩ := stageA hu hd1
  have hg := hu.1
  refine ⟨(S1G m).good _ (good_c3 hg), fun r => ?_, fun r hr => ?_, ?_⟩
  · rw [← S1_bdS]
    by_cases hr : r = Fin.last m
    · subst hr
      rw [last_succ, e3, c2]
      exact S1_bdS_zero (good_slSum (good_c1 hg) (zero_ne_last m).symm)
    · rw [m3 _ (Fin.succ_ne_zero r) (succ_ne_last hr), map_zero]
  · exact degSupp_S1 (d3' _ (Fin.succ_ne_zero r) (succ_ne_last hr))
  · exact degSupp_S1 (s := Fin.last m) d3

theorem exists_succ_of_mid {m : ℕ} {s : Fin (m + 2)} (h0 : s ≠ 0) (hs : s ≠ Fin.last (m + 1)) :
    ∃ r : Fin (m + 1), r ≠ Fin.last m ∧ s = r.succ := by
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 h0
  exact ⟨r, fun h => hs (by rw [h, last_succ]), rfl⟩

/-- The facts on `u_5`. -/
theorem stageC {m d : ℕ} {u : Ch (m + 2)} (hu : InC u d) (hd1 : 1 ≤ d) {v' : Ch (m + 1)}
    (hout : OutC v' (S1 (c3 u)) (d + 2)) :
    S1 (c5 u v') = 0 ∧ bdS (Fin.last (m + 1)) (c5 u v') = c2 u ∧
      (∀ s, s ≠ 0 → s ≠ Fin.last (m + 1) → bdS s (c5 u v') = 0) ∧ DegSupp (c5 u v') 0 0 ∧
      DegSupp (c5 u v') (Fin.last (m + 1)) (d + 2) ∧
      (∀ s, s ≠ 0 → s ≠ Fin.last (m + 1) → DegSupp (c5 u v') s 1) := by
  obtain ⟨_, _, _, _, e3, m3, d3, d30, d3'⟩ := stageA hu hd1
  have h0L := zero_ne_last m
  refine ⟨?_, ?_, fun s h0 hs => ?_, ?_, ?_, fun s h0 hs => ?_⟩
  · rw [c5, map_sub, ← last_succ, S1_bdS, S1_ins, hout.1, sub_self]
  · rw [c5, map_sub, e3, bdS_bdS, sub_zero]
  · obtain ⟨r, hr, rfl⟩ := exists_succ_of_mid h0 hs
    rw [c5, map_sub, m3 _ h0 hs, bdS_comm hs, bdS_ins hr, hout.2.1 r hr, map_zero, map_zero, sub_zero]
  · exact degSupp_sub d30 (degSupp_bdS_ne h0L (degSupp_ins_zero v'))
  · exact degSupp_sub d3 (degSupp_bdS (degSupp_ins (s := Fin.last m) hout.2.2.2))
  · obtain ⟨r, hr, rfl⟩ := exists_succ_of_mid h0 hs
    exact degSupp_sub (d3' _ h0 hs) (degSupp_bdS_ne hs (degSupp_ins (hout.2.2.1 r hr)))

/-- The step of the claim. -/
theorem step_spec {m d : ℕ} (V : GOp (m + 1) (m + 1)) {u : Ch (m + 2)} (hu : InC u d) (hd1 : 1 ≤ d)
    (hV : InC (S1 (c3 u)) (d + 2) → OutC (V.T (S1 (c3 u))) (S1 (c3 u)) (d + 2)) :
    OutC ((stepG V).T u) u d := by
  have hB := stageB hu hd1
  have hout := hV hB
  obtain ⟨e1, m1, d1, d1', _⟩ := stageA hu hd1
  obtain ⟨s5, e5, m5, d50, d5L, d5m⟩ := stageC hu hd1 hout
  have h0L := zero_ne_last m
  have hg5 := good_c5 hu.1 (V.good _ hB.1)
  set c := c5 u (V.T (S1 (c3 u))) with hc
  have h6 : bdS 0 (Qs 0 (Fin.last (m + 1)) c) = c := by
    have h := homotopyS h0L (good_slSum hg5 h0L.symm)
    rwa [bdS_eq_zero_of_deg0 d50, map_zero, add_zero, lift_Pk4_of_S1 (good_slSum hg5 h0L.symm) s5,
      sub_zero] at h
  rw [stepG_T]
  refine ⟨?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · rw [map_sub, e1, bdS_bdS, sub_zero]
  · by_cases h0 : s = 0
    · subst h0
      rw [map_sub, bdS_comm h0L, h6, e5, c2, sub_self]
    · rw [map_sub, m1 s h0 hs, bdS_comm hs, bdS_Qs_comm h0 hs, m5 s h0 hs, map_zero, map_zero,
        sub_zero]
  · by_cases h0 : s = 0
    · subst h0
      exact degSupp_sub (d1' 0 hs) (degSupp_bdS_ne hs (degSupp_Qs _ d50))
    · exact degSupp_sub (d1' s hs) (degSupp_bdS_ne hs (degSupp_lift_ne Qh h0 _ (d5m s h0 hs)))
  · exact degSupp_sub d1 (degSupp_bdS (degSupp_lift_ne Qh h0L.symm _ d5L))

/-- The operator of the claim, for `m + 1` slots and degree `d` in the last slot. -/
def claimG : (m : ℕ) → ℕ → GOp (m + 1) (m + 1)
  | 0, _ => GOp.zero 1 1
  | m + 1, d => if 4 < d then GOp.zero (m + 2) (m + 2) else stepG (claimG m (d + 2))

theorem outC_zero {n d : ℕ} {u : Ch (n + 1)} (hu : InC u d) (h4 : 4 < d) : OutC 0 u d := by
  have hu0 := eq_zero_of_deg_big hu.2.2.2 h4
  subst hu0
  exact ⟨map_zero _, fun s _ => map_zero _, fun s _ => degSupp_zero s 1, degSupp_zero _ _⟩

/-- **The claim** (06:405-415). -/
theorem claim_spec : ∀ (m d : ℕ) (u : Ch (m + 1)), InC u d → 1 ≤ d → 4 < d + 2 * m →
    OutC ((claimG m d).T u) u d
  | 0, d, u, hu, _, h4 => outC_zero hu (by omega)
  | m + 1, d, u, hu, hd1, h4 => by
    by_cases h : 4 < d
    · simp only [claimG, if_pos h]
      exact outC_zero hu h
    · simp only [claimG, if_neg h]
      exact step_spec _ hu hd1 fun hv => claim_spec m (d + 2) _ hv (by omega) (by omega)

end YMFlow.M2.Proofs.Curls
