module

public import YMFlow.M3.Proofs.Ends.Gh

/-!
# l.ends, helper: covariance and decay of the ghost traces

The ghost traces are covariant if `𝒩` is (`gg2_cv`, `gg1_cv`), and they are vertices if `𝒩` decays (`gg2_vx`, `gg1_vx`): the four factors of
`Tr(𝒩𝒟_i𝒩𝒟_j)` form a chain `i - k - φ' - l - j`, `φ - l`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- `𝒟` with slots: a field label, a gauge label and field labels. -/
theorem jv_ne {l : ℕ} {c : Fin (l + 2) → JSlot N} (h : jv b X l c ≠ 0) :
    ∃ (k : JLab N) (φ : GLab N) (is : Fin l → JLab N), c 0 = Lib.Graphs.sJ k ∧ c 1 = Lib.Graphs.sP φ ∧ (∀ r, c r.succ.succ = Lib.Graphs.sJ (is r)) ∧
      T3.mk (fun n => jointDker b X is n k.1 φ.1 k.2 φ.2) ≠ 0 := by
  obtain ⟨k, x, s, e⟩ | e := dSlots_cases (N := N) (l := l) fun r => (c r).1
  · have h0 : c 0 = Lib.Graphs.sJ (k, (c 0).2) := Prod.ext (congrFun e 0) rfl
    have h1 : c 1 = Lib.Graphs.sP (x, (c 1).2) := Prod.ext (congrFun e 1) rfl
    have h2 : ∀ r : Fin l, c r.succ.succ = Lib.Graphs.sJ (s r, (c r.succ.succ).2) := fun r => Prod.ext (congrFun e r.succ.succ) rfl
    refine ⟨(k, (c 0).2), (x, (c 1).2), fun r => (s r, (c r.succ.succ).2), h0, h1, h2, fun q => h ?_⟩
    have ec : c = Fin.cons (.inl k, (c 0).2) (Fin.cons (.inr x, (c 1).2) fun r => (.inl (s r), (c r.succ.succ).2)) := by
      funext r
      refine Fin.cases h0 (fun r => Fin.cases h1 (fun r => h2 r) r) r
    unfold jv
    rw [ec]
    refine Eq.trans (T3.ext fun n => ?_) q
    exact jointDVert_cons X k x (c 0).2 (c 1).2 (fun r => (s r, (c r.succ.succ).2)) n
  · refine absurd (T3.ext fun n => ?_) h
    exact congrFun (e (fun k φ (is : Fin l → JLab N) n => jointDker b X is n k.1 φ.1 k.2 φ.2) fun r => (c r).2) n

/-- The gauge slots near a field slot. -/
@[expose] def nG (b : ℕ) (s : JSlot N) : Set (JSlot N) := {p | ∃ φ : GLab N, p = Lib.Graphs.sP φ ∧ ∃ k : JLink, s.1 = .inl k ∧ k ∈ sJ b φ.1}

theorem nG_fin (hb : 0 < b) (s : JSlot N) : (nG b s).Finite := by
  rcases h : s.1 with k | x
  · refine ((sJ_fin (N := N) hb k).image Lib.Graphs.sP).subset ?_
    rintro p ⟨φ, rfl, k', hk, hm⟩
    have e : k = k' := Sum.inl_injective (h.symm.trans hk)
    exact ⟨φ, show k ∈ sJ b φ.1 from e ▸ hm, rfl⟩
  · refine Set.finite_empty.subset ?_
    rintro p ⟨φ, rfl, k', hk, hm⟩
    exact absurd (h.symm.trans hk) (by simp)

theorem jv1_near (hb : 0 < b) {c : Fin 3 → JSlot N} (h : jv b X 1 c ≠ 0) : (∃ k, (c 2).1 = .inl k) ∧ (c 0).1 = (c 2).1 ∧ c 1 ∈ nG b (c 2) := by
  obtain ⟨k, φ, is, h0, h1, h2, q⟩ := jv_ne h
  obtain ⟨a, d⟩ := dker_supp hb is k φ q
  have e2 : c 2 = Lib.Graphs.sJ (is 0) := h2 0
  have e : (c 2).1 = .inl k.1 := by rw [e2, ← a 0]; rfl
  refine ⟨⟨_, e⟩, ?_, ⟨φ, h1, k.1, e, d⟩⟩
  rw [e, h0]; rfl

theorem jv2_near (hb : 0 < b) {c : Fin 4 → JSlot N} (h : jv b X 2 c ≠ 0) : (∃ k, (c 2).1 = .inl k) ∧ (c 0).1 = (c 2).1 ∧ c 1 ∈ nG b (c 2) := by
  obtain ⟨k, φ, is, h0, h1, h2, q⟩ := jv_ne h
  obtain ⟨a, d⟩ := dker_supp hb is k φ q
  have e2 : c 2 = Lib.Graphs.sJ (is 0) := h2 0
  have e : (c 2).1 = .inl k.1 := by rw [e2, ← a 0]; rfl
  refine ⟨⟨_, e⟩, ?_, ⟨φ, h1, k.1, e, d⟩⟩
  rw [e, h0]; rfl

theorem slot_fin (s : JSlot N) : {p : JSlot N | p.1 = s.1}.Finite :=
  ((Set.finite_singleton s.1).prod (Set.finite_univ (α := LieIdx N))).subset fun _ hp => ⟨hp, trivial⟩

theorem pi2_fin {P : Type} {A B : Set P} (hA : A.Finite) (hB : B.Finite) : {y : Fin 2 → P | y 0 ∈ A ∧ y 1 ∈ B}.Finite := by
  refine ((hA.prod hB).image fun p : P × P => (![p.1, p.2] : Fin 2 → P)).subset fun y hy => ?_
  exact ⟨(y 0, y 1), ⟨hy.1, hy.2⟩, vec2 y⟩

theorem v22_sm (hb : 0 < b) (F : (Fin 2 → JSlot N) → T3) (x : Fin 2 → JSlot N) : Sm fun y : Fin 2 → JSlot N => V22 b X (Sum.elim x y) * F y :=
  sm_fin (pi2_fin (nG_fin hb (x 0)) (slot_fin (x 0))) fun y hy => by
    obtain ⟨-, h1, h2⟩ := jv2_near hb (left_ne_zero_of_mul hy)
    exact ⟨h2, h1⟩

theorem v33_sm (hb : 0 < b) (F : (Fin 2 ⊕ Fin 2 → JSlot N) → T3) (x : Fin 2 → JSlot N) :
    Sm fun y : Fin 2 ⊕ Fin 2 → JSlot N => V33 b X (Sum.elim x y) * F y := by
  refine sm_fin (s := {y | (y (.inl 0) ∈ nG b (x 1) ∧ y (.inl 1) ∈ {p : JSlot N | p.1 = (x 0).1}) ∧
    (y (.inr 0) ∈ nG b (x 0) ∧ y (.inr 1) ∈ {p : JSlot N | p.1 = (x 1).1})}) ?_ fun y hy => ?_
  · refine (((pi2_fin (nG_fin hb (x 1)) (slot_fin (x 0))).prod (pi2_fin (nG_fin hb (x 0)) (slot_fin (x 1)))).image
      fun p : (Fin 2 → JSlot N) × (Fin 2 → JSlot N) => (Sum.elim p.1 p.2 : Fin 2 ⊕ Fin 2 → JSlot N)).subset fun y hy => ?_
    exact ⟨(fun r => y (.inl r), fun r => y (.inr r)), ⟨hy.1, hy.2⟩, funext fun r => by cases r <;> rfl⟩
  · have hy' := left_ne_zero_of_mul hy
    obtain ⟨-, h1, h2⟩ := jv1_near hb (left_ne_zero_of_mul hy')
    obtain ⟨-, h3, h4⟩ := jv1_near hb (right_ne_zero_of_mul hy')
    exact ⟨⟨h4, h1⟩, h2, h3⟩

/-- **The ghost traces are covariant.** -/
theorem gg2_cv (hb : 0 < b) {Nk : TKer N (Pt ℤ) JLink} (hN : Cv X (jointSiteSites b) (kN Nk)) :
    Cv X (jointLinkSites b) (gg2 (jD2 b X) (tl Nk.lab)) := by
  have h := cv_restr ((V22_cv hb).fold (sok_jointSite hb) hN (v22_sm hb (kN Nk)))
  have e : gg2 (jD2 b X) (tl Nk.lab) = fun x => ∑' y : Fin 2 → JSlot N, V22 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) y) * kN Nk y := funext (gg2_fold Nk)
  rw [e]; exact h

theorem gg1_cv (hb : 0 < b) {Nk : TKer N (Pt ℤ) JLink} (hN : Cv X (jointSiteSites b) (kN Nk)) :
    Cv X (jointLinkSites b) (gg1 (jD1 b X) (tl Nk.lab)) := by
  have h := cv_restr ((V33_cv hb).fold (sok_jointSite hb) (N22_cv hN) (v33_sm hb (N22 Nk)))
  have e : gg1 (jD1 b X) (tl Nk.lab) = fun x => ∑' y : Fin 2 ⊕ Fin 2 → JSlot N, V33 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) y) * N22 Nk y := funext (gg1_fold Nk)
  rw [e]; exact h

/-! ## Decay -/

theorem kN_gb {Nk : TKer N (Pt ℤ) JLink} (hN : Vx X (jointSiteSites b) (kN Nk)) : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ Gb (jointSiteSites b) K A (kN Nk) := by
  obtain ⟨c, _, K, A, hA, h⟩ := hN.fd; exact ⟨K, A, hA, h.gb⟩

theorem v22_fe (hb : 0 < b) {Nk : TKer N (Pt ℤ) JLink} (hN : Vx X (jointSiteSites b) (kN Nk)) :
    Fe (jointSiteSites b) fun z : Fin 2 ⊕ Fin 2 → JSlot N => V22 b X z * kN Nk fun r => z (.inr r) := by
  obtain ⟨K, A, hA, h⟩ := kN_gb hN
  exact Fe.mul ((jv_vx hb 2).equiv e22).fd ⟨_, A, hA, h.pull hA (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)⟩

@[expose] def a4 : Fin 3 → Fin 4 := ![0, 1, 2]
@[expose] def b4 : Fin 2 → Fin 4 := ![1, 3]
@[expose] def c4 : Fin 4 → Fin 2 ⊕ (Fin 2 ⊕ Fin 2) := ![.inr (.inl 1), .inr (.inr 0), .inl 0, .inr (.inr 1)]

theorem v33_fe (hb : 0 < b) {Nk : TKer N (Pt ℤ) JLink} (hN : Vx X (jointSiteSites b) (kN Nk)) :
    Fe (jointSiteSites b) fun z : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) → JSlot N => V33 b X z * N22 Nk fun r => z (.inr r) := by
  obtain ⟨K, A, hA, h⟩ := kN_gb hN
  have h1 := Fe.glue (jv_vx (X := X) hb 1).fd hN.fd a4 b4 (a := 1) (b := 0) (by decide) (by decide)
  have h2 := Fe.glue h1 (jv_vx (X := X) hb 1).fd c4 (fun r => e33 (.inr r)) (a := 3) (b := 0) (by decide) (by decide)
  refine (Fe.mul h2 ⟨_, A, hA, h.pull hA (fun r : Fin 2 => (.inr (.inl r) : Fin 2 ⊕ (Fin 2 ⊕ Fin 2)))⟩).congr fun z => ?_
  have e1 : (fun r => z (c4 (a4 r))) = fun r => z (e33 (.inl r)) := by funext r; fin_cases r <;> rfl
  have e2 : (fun r => z (c4 (b4 r))) = fun r => z (.inr (.inr r)) := by funext r; fin_cases r <;> rfl
  rw [e1, e2]
  unfold V33 N22
  ring

/-- **The ghost traces of a decaying `𝒩` are vertices.** -/
theorem gg2_vx (hb : 0 < b) {Nk : TKer N (Pt ℤ) JLink} (hN : Vx X (jointSiteSites b) (kN Nk)) (hw : IsWt (wS (N := N) (jointSiteSites b))) :
    Vx X (jointLinkSites b) (gg2 (jD2 b X) (tl Nk.lab)) := by
  have h := vx_restr (Vx.fold (sok_jointSite hb) hw (V22_cv hb) hN.cv (v22_fe hb hN)).2
  have e : gg2 (jD2 b X) (tl Nk.lab) = fun x => ∑' y : Fin 2 → JSlot N, V22 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) y) * kN Nk y := funext (gg2_fold Nk)
  rw [e]; exact h

theorem gg1_vx (hb : 0 < b) {Nk : TKer N (Pt ℤ) JLink} (hN : Vx X (jointSiteSites b) (kN Nk)) (hw : IsWt (wS (N := N) (jointSiteSites b))) :
    Vx X (jointLinkSites b) (gg1 (jD1 b X) (tl Nk.lab)) := by
  have h := vx_restr (Vx.fold (sok_jointSite hb) hw (V33_cv hb) (N22_cv hN.cv) (v33_fe hb hN)).2
  have e : gg1 (jD1 b X) (tl Nk.lab) = fun x => ∑' y : Fin 2 ⊕ Fin 2 → JSlot N, V33 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) y) * N22 Nk y := funext (gg1_fold Nk)
  rw [e]; exact h

end YMFlow.M3.Proofs.Ends
