module

public import YMFlow.M3.Proofs.Ends.Split

/-!
# l.ends, helper: the graphs with gapped lines as graphs of the merged vertices

Step 3 of the proof (B:607-612), continued: the cubic graphs with one or two gapped lines, the quartic graph with one gapped line and the
pairings of the tadpoles are sums per cell of the merged vertices `P4`, `U2`, `U4`, `U6` with the lines `r`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ}
variable {V : (Fin 3 → S × LieIdx N) → T3} {V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {p : S × LieIdx N → T3} {g r : (Fin 2 → S × LieIdx N) → T3}

/-- The graph of a vertex of two slots and one line. -/
@[expose] def qd (cp : S → Pt ℤ) (W L : (Fin 2 → S × LieIdx N) → T3) : T3 := cs cp (0 : Fin 2) fun x => W x * L x

theorem cons3_0 {P : Type} (a b c : P) : (![a, b, c] : Fin 3 → P) 0 = a := rfl

theorem cons3_1 {P : Type} (a b c : P) : (![a, b, c] : Fin 3 → P) 1 = b := rfl

theorem cons3_2 {P : Type} (a b c : P) : (![a, b, c] : Fin 3 → P) 2 = c := rfl

/-- Two lines which cross. -/
theorem cross_tp {a b : (Fin 2 → S × LieIdx N) → T3} (ha : Tp X dS a) (hb : Tp X dS b) :
    Tp X dS fun x : Fin 2 ⊕ Fin 2 → S × LieIdx N => a ![x (.inl 0), x (.inr 0)] * b ![x (.inl 1), x (.inr 1)] := by
  have h := (ha.mul hb).equiv eX
  have e : (fun x : Fin 2 ⊕ Fin 2 → S × LieIdx N => a ![x (.inl 0), x (.inr 0)] * b ![x (.inl 1), x (.inr 1)]) =
      fun x => a (fun i => x (eX (.inl i))) * b fun i => x (eX (.inr i)) := by
    funext x
    refine congrArg₂ (· * ·) (congrArg a ?_) (congrArg b ?_) <;> funext i <;> fin_cases i <;> rfl
  rw [e]; exact h

/-- **The cubic graph with a gapped line in the first place.** -/
theorem cub_one (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) {a b : (Fin 2 → S × LieIdx N) → T3} (ha : Tp X dS a) (hb : Tp X dS b) :
    cub cp V (fun _ => 1) ![g, a, b] = cs cp (.inl 0) fun x => P4 V g x * (a ![x (.inl 0), x (.inr 0)] * b ![x (.inl 1), x (.inr 1)]) := by
  obtain ⟨h1, h2, h3⟩ := P4_fold hV hg
  have hd : Dn dS fun z => VV V z * L3 ![g, a, b] z :=
    cub_dn_g hV (fun i => by fin_cases i <;> [exact hg.tp; exact ha; exact hb]) hg
  have e := (Vx.fold_cs hS h1 hg.cv h2 (cross_tp ha hb)).2 (.inl 0) (.inl (.inl 0))
  simp only [← h3] at e
  rw [e]
  unfold cub
  simp only [one_smul]
  rw [← hd.relabel hS eP (.inl (.inl 0)) (.inl 0)]
  refine cs_congr fun z _ => ?_
  rw [L3_eq, cons3_0, cons3_1, cons3_2]
  have e1 : (![z (eP (.inl 0)), z (eP (.inr 0))] : Fin 2 → S × LieIdx N) = fun i => z (.inr i) := by funext i; fin_cases i <;> rfl
  have e2 : (![z (eP (.inl 1)), z (eP (.inr 1))] : Fin 2 → S × LieIdx N) = ![z (.inl (.inl 0)), z (.inl (.inr 0))] := by funext i; fin_cases i <;> rfl
  have e3 : (![z (eP (.inl 2)), z (eP (.inr 2))] : Fin 2 → S × LieIdx N) = ![z (.inl (.inl 1)), z (.inl (.inr 1))] := by funext i; fin_cases i <;> rfl
  rw [e1, e2, e3]; ring

/-- The quartic graph with one gapped line. -/
theorem qua_one (hS : StOk N dS cp) (hV : Vx X dS V') (hg : Vx X dS g) (hr : Tp X dS r) : qua cp V' r g = qd cp (U2 V' g) r := by
  refine Eq.trans ?_ ((Vx.fold_cs hS hV.cv hg.cv (quad_fe hV hg) hr).2 0 (.inl 0)).symm
  exact cs_congr fun z _ => by ring

/-- The cubic graph with two gapped lines. -/
theorem cub_two (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (hr : Tp X dS r) : cub cp V (fun _ => 1) ![g, r, g] = qd cp (U4 V g) r := by
  have hP := P4_vx hS hV hg
  rw [cub_one hS hV hg hr hg.tp, show U4 V g = _ from funext U4_eq, ← qua_one hS (hP.equiv eX) hg hr,
    ← (Dn.of hP (cross_tp hr hg.tp)).relabel hS eX (.inl 0) (.inl 0)]
  refine cs_congr fun z _ => congrArg _ (congrArg₂ (· * ·) (congrArg r ?_) (congrArg g ?_)) <;> funext i <;> fin_cases i <;> rfl

/-- The slots of `tad V r`. -/
theorem tad_fold (hS : StOk N dS cp) (hV : Vx X dS V) (hr : Tp X dS r) :
    (∀ i : S × LieIdx N, Sm fun y : Fin 2 → S × LieIdx N => V ![i, y 0, y 1] * r y) ∧ Vx X dS fun x : Fin 1 → S × LieIdx N => tad V r (x 0) := by
  have e : ∀ z : Fin 1 ⊕ Fin 2 → S × LieIdx N, (fun i => z ((finSumFinEquiv (m := 1) (n := 2)).symm i)) = ![z (.inl 0), z (.inr 0), z (.inr 1)] := fun z => by
    funext i; fin_cases i <;> rfl
  have h1 : Cv X dS fun z : Fin 1 ⊕ Fin 2 → S × LieIdx N => V ![z (.inl 0), z (.inr 0), z (.inr 1)] := by
    have := hV.cv.equiv (finSumFinEquiv (m := 1) (n := 2)).symm
    simp only [e] at this; exact this
  have h2 : Fe dS fun z : Fin 1 ⊕ Fin 2 → S × LieIdx N => V ![z (.inl 0), z (.inr 0), z (.inr 1)] * r fun i => z (.inr i) := by
    have h3 := Fe.pull hV.fd (finSumFinEquiv (m := 1) (n := 2)).symm.surjective
    simp only [e] at h3
    obtain ⟨K, A, hA, h⟩ := hr.gb
    exact h3.mul ⟨_, A, hA, h.pull hA Sum.inr⟩
  have h := Vx.fold hS.ok hS.wt h1 hr.cv h2
  exact ⟨fun i => h.1 fun _ => i, h.2⟩

/-- The density of a pairing. -/
theorem pai_dn {f h : S × LieIdx N → T3} (hf : Vx X dS fun x : Fin 1 → S × LieIdx N => f (x 0)) (hh : Vx X dS fun x : Fin 1 → S × LieIdx N => h (x 0))
    (hg : Vx X dS g) : Dn dS fun x : Fin 2 → S × LieIdx N => f (x 0) * g x * h (x 1) := by
  refine (Dn.of hg (((hf.tp.mul hh.tp)).equiv (finSumFinEquiv (m := 1) (n := 1)))).congr fun x => ?_
  show f (x 0) * g x * h (x 1) = g x * (f (x 0) * h (x 1))
  ring

/-- **The pairing of a vertex with the tadpole of `r`.** -/
theorem pai_one (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (hp : Vx X dS fun x : Fin 1 → S × LieIdx N => p (x 0)) (hr : Tp X dS r) :
    pai cp g p (tad V r) = qd cp (U6 V p g) r := by
  obtain ⟨h1, h2⟩ := U6_fold hV hg hp
  obtain ⟨hd, e⟩ := Vx.fold_cs hS h1 hg.cv h2 hr
  refine Eq.trans ?_ ((cs_swap hS.ok hS.fc hS.cell hd.inv hd.fd (0 : Fin 2) (0 : Fin 2)).symm.trans ?_)
  · refine cs_congr fun y _ => ?_
    have h3 := ((tad_fold hS hV hr).1 (y 1)).summable.tsum_mul_left (p (y 0) * g y)
    refine h3.symm.trans (tsum_congr fun x => ?_)
    show _ = p (y 0) * V ![y 1, x 0, x 1] * g y * r x
    ring
  · exact (cs_iter (hd.sc hS (.inl 0))).2.symm.trans (e 0 (.inl 0)).symm

/-- **The pairing of the tadpoles of `r`.** -/
theorem pai_two (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (hr : Tp X dS r) :
    pai cp g (tad V r) (tad V r) = qua cp (P4 V g) r r := by
  obtain ⟨h1, h2, h3⟩ := P4_fold hV hg
  obtain ⟨hd, e⟩ := Vx.fold_cs hS h1 hg.cv h2 (hr.mul hr)
  simp only [← h3] at e
  refine Eq.trans ?_ ((cs_swap hS.ok hS.fc hS.cell hd.inv hd.fd (.inl 0 : Fin 2 ⊕ Fin 2) (0 : Fin 2)).symm.trans ?_)
  · refine cs_congr fun y _ => ?_
    have t := fun i => (tad_fold hS hV hr).1 i
    let E := (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin 2) (S × LieIdx N)).symm
    have k : ∀ q : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N), (VV V fun i => Sum.elim (E q) y (eP i)) * g y * (r q.1 * r q.2) =
        (V ![y 0, q.1 0, q.1 1] * r q.1) * (g y * (V ![y 1, q.2 0, q.2 1] * r q.2)) := fun q => by
      have e1 : (fun i => Sum.elim (E q) y (eP (.inl i))) = ![y 0, q.1 0, q.1 1] := by funext i; fin_cases i <;> rfl
      have e2 : (fun i => Sum.elim (E q) y (eP (.inr i))) = ![y 1, q.2 0, q.2 1] := by funext i; fin_cases i <;> rfl
      show (V _ * V _) * g y * _ = _
      rw [e1, e2]; ring
    have hs : Sm fun q : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N) => (V ![y 0, q.1 0, q.1 1] * r q.1) * (g y * (V ![y 1, q.2 0, q.2 1] * r q.2)) := by
      refine Sm.of_le ((Summable.mul_of_nonneg (t (y 0)) (t (y 1)) (fun _ => n3_nonneg _) fun _ => n3_nonneg _).mul_left (n3 (g y))) fun q => ?_
      refine (n3_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (n3_mul_le _ _) (n3_nonneg _)).trans (le_of_eq (by ring)))
    rw [← E.tsum_eq]
    refine Eq.trans ?_ (tsum_congr fun q => (k q).symm)
    rw [hs.tsum_prod, tsum_congr fun a => ((((t (y 1)).mul_left (g y)).summable).tsum_mul_left (V ![y 0, a 0, a 1] * r a)),
      tsum_congr fun a => congrArg (V ![y 0, a 0, a 1] * r a * ·) ((t (y 1)).summable.tsum_mul_left (g y)), (t (y 0)).summable.tsum_mul_right]
    exact mul_assoc _ _ _
  · exact (cs_iter (hd.sc hS (.inl (.inl 0)))).2.symm.trans (e (.inl 0) (.inl (.inl 0))).symm

end YMFlow.M3.Proofs.Ends
