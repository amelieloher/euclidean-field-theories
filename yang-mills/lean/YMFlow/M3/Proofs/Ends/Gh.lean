module

public import YMFlow.M3.Proofs.Ends.Ret
public import YMFlow.M3.Proofs.Ends.Merge
public import YMFlow.M3.Proofs.Ends.GhostMinus
public import YMFlow.Lib.Graphs.XQ1

/-!
# l.ends, helper: the ghost traces on the joint space

`Tr(𝒩𝒟_{ij})` and `Tr(𝒩𝒟_i𝒩𝒟_j)` are finite sums at given slots (`ghSm`), covariant (`gg2_cv`, `gg1_cv`), and vertices if `𝒩` decays (`gg2_vx`, `gg1_vx`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- The derivatives of `𝒟` at given labels. -/
@[expose] def jD2 (b : ℕ) (X : Lie N) (x : Fin 2 → JLab N) (k : JLab N) (φ : GLab N) : T3 := T3.mk fun n => jointDker b X x n k.1 φ.1 k.2 φ.2
@[expose] def jD1 (b : ℕ) (X : Lie N) (i k : JLab N) (φ : GLab N) : T3 := T3.mk fun n => jointDker b X ![i] n k.1 φ.1 k.2 φ.2

theorem dker_supp (hb : 0 < b) {m : ℕ} (is : Fin m → JLab N) (k : JLab N) (φ : GLab N) (h : T3.mk (fun n => jointDker b X is n k.1 φ.1 k.2 φ.2) ≠ 0) :
    (∀ r, (is r).1 = k.1) ∧ k.1 ∈ sJ b φ.1 := by
  constructor
  · intro r
    by_contra q
    exact h (T3.ext fun n => dker_off_r b hb X is k φ r q n)
  · by_contra q
    refine h ((tT_jointDker hb X is k φ).trans ?_)
    exact (tT_congr (g := fun _ => 0) (Eventually.of_forall fun t => (gvf_joint hb X).off_supp (List.ofFn is) k φ t q)).trans tT_zero

theorem sJ_fin (hb : 0 < b) (k : JLink) : {φ : GLab N | k ∈ sJ b φ.1}.Finite := by
  have h := ((gvf_joint (N := N) hb 0).fin k).prod (Set.finite_univ (α := LieIdx N))
  exact h.subset fun φ hφ => ⟨hφ, trivial⟩

theorem lab_fin (k : JLink) : {p : JLab N | p.1 = k}.Finite :=
  ((Set.finite_singleton k).prod (Set.finite_univ (α := LieIdx N))).subset fun _ hp => ⟨hp, trivial⟩

/-- **The ghost traces are finite sums.** -/
theorem ghSm (hb : 0 < b) (M : GLab N → JLab N → T3) : GhSm (jD2 b X) (jD1 b X) M where
  two x := sm_fin ((sJ_fin hb (x 0).1).prod (lab_fin (x 0).1)) fun p hp => by
    obtain ⟨h1, h2⟩ := dker_supp hb _ _ _ (right_ne_zero_of_mul hp)
    have a0 : (x 0).1 = p.2.1 := h1 0
    exact ⟨show (x 0).1 ∈ sJ b p.1.1 from a0 ▸ h2, a0.symm⟩
  one x := sm_fin ((sJ_fin hb (x 1).1).prod ((lab_fin (x 0).1).prod ((sJ_fin hb (x 0).1).prod (lab_fin (x 1).1)))) fun p hp => by
    obtain ⟨h1, h2⟩ := dker_supp hb _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp))
    obtain ⟨h3, h4⟩ := dker_supp hb _ _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul hp))
    have a0 : (x 0).1 = p.2.1.1 := h1 0
    have b0 : (x 1).1 = p.2.2.2.1 := h3 0
    exact ⟨show (x 1).1 ∈ sJ b p.1.1 from b0 ▸ h4, a0.symm, show (x 0).1 ∈ sJ b p.2.2.1.1 from a0 ▸ h2, b0.symm⟩

/-! ## The slots on the joint sites -/


@[expose] def kN (Nk : TKer N (Pt ℤ) JLink) (y : Fin 2 → JSlot N) : T3 := kSlots (T := JSite) Sum.inr Sum.inl (tl Nk.lab) y
@[expose] def jv (b : ℕ) (X : Lie N) (l : ℕ) (c : Fin (l + 2) → JSlot N) : T3 := T3.mk (jointDVert b X (l := l) c)

theorem kN_mk (Nk : TKer N (Pt ℤ) JLink) (φ : GLab N) (k : JLab N) : kN Nk ![Lib.Graphs.sP φ, Lib.Graphs.sJ k] = tl Nk.lab φ k :=
  kSlots_mk Sum.inr_injective Sum.inl_injective (tl Nk.lab) (cfg := ![Lib.Graphs.sP φ, Lib.Graphs.sJ k]) (s := φ.1) (s' := k.1) rfl rfl

theorem kN_ne {Nk : TKer N (Pt ℤ) JLink} {y : Fin 2 → JSlot N} (h : kN Nk y ≠ 0) : ∃ p : GLab N × JLab N, ![Lib.Graphs.sP p.1, Lib.Graphs.sJ p.2] = y := by
  by_contra q
  refine h (kSlots_off _ fun hh => q ?_)
  obtain ⟨⟨x, hx⟩, e, he⟩ := hh
  refine ⟨((x, (y 0).2), (e, (y 1).2)), funext fun r => ?_⟩
  fin_cases r
  exacts [Prod.ext hx rfl, Prod.ext he rfl]

theorem jv2_mk (x : Fin 2 → JLab N) (k : JLab N) (φ : GLab N) : jv b X 2 ![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ (x 0), Lib.Graphs.sJ (x 1)] = jD2 b X x k φ := by
  have e : (![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ (x 0), Lib.Graphs.sJ (x 1)] : Fin 4 → JSlot N) = Fin.cons (.inl k.1, k.2) (Fin.cons (.inr φ.1, φ.2) fun r => (.inl (x r).1, (x r).2)) := by
    funext r; fin_cases r <;> rfl
  unfold jv
  rw [e]
  exact T3.ext fun n => jointDVert_cons X k.1 φ.1 k.2 φ.2 x n

theorem jv1_mk (i k : JLab N) (φ : GLab N) : jv b X 1 ![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ i] = jD1 b X i k φ := by
  have e : (![Lib.Graphs.sJ k, Lib.Graphs.sP φ, Lib.Graphs.sJ i] : Fin 3 → JSlot N) = Fin.cons (.inl k.1, k.2) (Fin.cons (.inr φ.1, φ.2) fun r => (.inl ((![i] : Fin 1 → JLab N) r).1, (![i] r).2)) := by
    funext r; fin_cases r <;> rfl
  unfold jv
  rw [e]
  exact T3.ext fun n => jointDVert_cons X k.1 φ.1 k.2 φ.2 ![i] n

theorem jv_vx (hb : 0 < b) (l : ℕ) : Vx X (jointSiteSites b) (jv (N := N) b X l) :=
  Vx.of_vok (V := fun _ => jv b X l) (vok_jointDVert hb X l) (sok_jointSite hb) (finCell_jointSite hb)

/-- The slots of `𝒟_{ij}` and those of `𝒟_i`, `𝒟_j`. -/
@[expose] def e22 : Fin 4 ≃ Fin 2 ⊕ Fin 2 := Equiv.ofBijective ![.inr 1, .inr 0, .inl 0, .inl 1] (by decide)
@[expose] def e33 : Fin 3 ⊕ Fin 3 ≃ Fin 2 ⊕ (Fin 2 ⊕ Fin 2) :=
  Equiv.ofBijective (Sum.elim ![.inr (.inl 1), .inr (.inr 0), .inl 0] ![.inr (.inr 1), .inr (.inl 0), .inl 1]) (by decide)

@[expose] def V22 (b : ℕ) (X : Lie N) (z : Fin 2 ⊕ Fin 2 → JSlot N) : T3 := jv b X 2 fun r => z (e22 r)
@[expose] def V33 (b : ℕ) (X : Lie N) (z : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) → JSlot N) : T3 := jv b X 1 (fun r => z (e33 (.inl r))) * jv b X 1 fun r => z (e33 (.inr r))
@[expose] def N22 (Nk : TKer N (Pt ℤ) JLink) (y : Fin 2 ⊕ Fin 2 → JSlot N) : T3 := kN Nk (fun r => y (.inl r)) * kN Nk fun r => y (.inr r)

theorem V22_cv (hb : 0 < b) : Cv X (jointSiteSites b) (V22 (N := N) b X) := (jv_vx hb 2).cv.equiv e22
theorem V33_cv (hb : 0 < b) : Cv X (jointSiteSites b) (V33 (N := N) b X) := ((jv_vx hb 1).cv.mul (jv_vx hb 1).cv).equiv e33

/-- The values of the folded functions at field labels. -/
theorem V22_at (x : Fin 2 → JLab N) (k : JLab N) (φ : GLab N) : V22 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) ![Lib.Graphs.sP φ, Lib.Graphs.sJ k]) = jD2 b X x k φ := by
  rw [← jv2_mk]; unfold V22
  refine congrArg _ (funext fun r => ?_); fin_cases r <;> rfl

theorem V33_at (x : Fin 2 → JLab N) (k l : JLab N) (φ φ' : GLab N) :
    V33 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) (Sum.elim ![Lib.Graphs.sP φ, Lib.Graphs.sJ k] ![Lib.Graphs.sP φ', Lib.Graphs.sJ l])) = jD1 b X (x 0) k φ' * jD1 b X (x 1) l φ := by
  rw [← jv1_mk, ← jv1_mk]; unfold V33
  refine congrArg₂ (· * ·) (congrArg _ (funext fun r => ?_)) (congrArg _ (funext fun r => ?_)) <;> fin_cases r <;> rfl

theorem pair_inj : Function.Injective fun p : GLab N × JLab N => (![Lib.Graphs.sP p.1, Lib.Graphs.sJ p.2] : Fin 2 → JSlot N) := fun p q h => by
  have h0 : Lib.Graphs.sP p.1 = Lib.Graphs.sP q.1 := congrFun h 0
  have h1 : Lib.Graphs.sJ p.2 = Lib.Graphs.sJ q.2 := congrFun h 1
  have a0 : p.1.1 = q.1.1 := Sum.inr_injective (congrArg (fun s : JSlot N => s.1) h0)
  have b0 : p.1.2 = q.1.2 := congrArg (fun s : JSlot N => s.2) h0
  have a1 : p.2.1 = q.2.1 := Sum.inl_injective (congrArg (fun s : JSlot N => s.1) h1)
  have b1 : p.2.2 = q.2.2 := congrArg (fun s : JSlot N => s.2) h1
  exact Prod.ext (Prod.ext a0 b0) (Prod.ext a1 b1)

theorem gg2_fold (Nk : TKer N (Pt ℤ) JLink) (x : Fin 2 → JLab N) :
    gg2 (jD2 b X) (tl Nk.lab) x = ∑' y : Fin 2 → JSlot N, V22 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) y) * kN Nk y := by
  rw [← pair_inj.tsum_eq (f := fun y : Fin 2 → JSlot N => V22 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) y) * kN Nk y) fun y hy => kN_ne (right_ne_zero_of_mul hy)]
  exact tsum_congr fun p => by rw [V22_at, kN_mk, mul_comm]

/-- The labels `(φ,k,φ',l)` as slots. -/
@[expose] def q4 (p : GLab N × JLab N × GLab N × JLab N) : Fin 2 ⊕ Fin 2 → JSlot N := Sum.elim ![Lib.Graphs.sP p.1, Lib.Graphs.sJ p.2.1] ![Lib.Graphs.sP p.2.2.1, Lib.Graphs.sJ p.2.2.2]

theorem q4_inj : Function.Injective (q4 (N := N)) := fun p q h => by
  have h0 : (p.1, p.2.1) = (q.1, q.2.1) := pair_inj (funext fun r => congrFun h (.inl r))
  have h1 : (p.2.2.1, p.2.2.2) = (q.2.2.1, q.2.2.2) := pair_inj (funext fun r => congrFun h (.inr r))
  obtain ⟨a, b⟩ := Prod.ext_iff.mp h0
  obtain ⟨c, d⟩ := Prod.ext_iff.mp h1
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

theorem q4_surj {Nk : TKer N (Pt ℤ) JLink} {y : Fin 2 ⊕ Fin 2 → JSlot N} (h : N22 Nk y ≠ 0) : ∃ p, q4 p = y := by
  obtain ⟨p, hp⟩ := kN_ne (left_ne_zero_of_mul h)
  obtain ⟨q, hq⟩ := kN_ne (right_ne_zero_of_mul h)
  refine ⟨(p.1, p.2, q.1, q.2), funext fun r => ?_⟩
  rcases r with r | r
  · exact congrFun hp r
  · exact congrFun hq r

theorem gg1_term (Nk : TKer N (Pt ℤ) JLink) (x : Fin 2 → JLab N) (p : GLab N × JLab N × GLab N × JLab N) :
    V33 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) (q4 p)) * N22 Nk (q4 p) =
      tl Nk.lab p.1 p.2.1 * jD1 b X (x 0) p.2.1 p.2.2.1 * (tl Nk.lab p.2.2.1 p.2.2.2 * jD1 b X (x 1) p.2.2.2 p.1) := by
  have e : N22 Nk (q4 p) = tl Nk.lab p.1 p.2.1 * tl Nk.lab p.2.2.1 p.2.2.2 := congrArg₂ (· * ·) (kN_mk Nk p.1 p.2.1) (kN_mk Nk p.2.2.1 p.2.2.2)
  rw [e]; unfold q4
  rw [V33_at]; ring

theorem gg1_fold (Nk : TKer N (Pt ℤ) JLink) (x : Fin 2 → JLab N) :
    gg1 (jD1 b X) (tl Nk.lab) x = ∑' y : Fin 2 ⊕ Fin 2 → JSlot N, V33 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) y) * N22 Nk y := by
  rw [← q4_inj.tsum_eq (f := fun y => V33 b X (Sum.elim (fun r => Lib.Graphs.sJ (x r)) y) * N22 Nk y) fun y hy => q4_surj (right_ne_zero_of_mul hy)]
  exact tsum_congr fun p => (gg1_term Nk x p).symm

/-! ## Covariance -/

/-- Field slots only. -/
theorem cv_restr {V : (Fin 2 → JSlot N) → T3} (h : Cv X (jointSiteSites b) V) : Cv X (jointLinkSites b) fun x : Fin 2 → JLab N => V fun r => Lib.Graphs.sJ (x r) :=
  fun u s α => h u (fun r => .inl (s r)) α

theorem vx_restr {V : (Fin 2 → JSlot N) → T3} (h : Vx X (jointSiteSites b) V) : Vx X (jointLinkSites b) fun x : Fin 2 → JLab N => V fun r => Lib.Graphs.sJ (x r) where
  cv := cv_restr h.cv
  fd := by
    obtain ⟨c, hc, K, A, hA, h⟩ := h.fd
    exact ⟨c, hc, K, A, hA, fun g r s => h (fun r => Lib.Graphs.sJ (g r)) r s⟩

theorem N22_cv {Nk : TKer N (Pt ℤ) JLink} (hN : Cv X (jointSiteSites b) (kN Nk)) : Cv X (jointSiteSites b) (N22 Nk) := hN.mul hN

end YMFlow.M3.Proofs.Ends
