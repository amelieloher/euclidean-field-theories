module

public import YMFlow.M3.Proofs.Ends.Ker
public import YMFlow.Lib.LatticeSym.XT1

/-!
# l.ends, helper: the gapped and the retained ghosts (B:574, B:607-612)

If `𝒩(φ,k) = 0` for `φ ∈ bℤ⁴` and fine `k`, the ghost traces are the sum of those of the fine and of the coarse columns of `𝒩` (`gg2_split`, `gg1_split`):
a coarse row of `𝒟` sees only the points of `bℤ⁴`. The traces of the coarse columns are those of the coarse lattice (`gg_coarse`), the traces of the fine
columns at fine labels are those of the fine lattice (`gg_fine`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-! ## Embeddings -/

section Emb

variable {F F' Gp Gp' : Type} {i : F' → F} {g : Gp' → Gp} {D2 : (Fin 2 → F) → F → Gp → T3} {D1 : F → F → Gp → T3} {M : Gp → F → T3}
  {D2' : (Fin 2 → F') → F' → Gp' → T3} {D1' : F' → F' → Gp' → T3} {M' : Gp' → F' → T3}

theorem gg2_emb (hi : Function.Injective i) (hg : Function.Injective g) (h2 : ∀ x k φ, D2 (fun r => i (x r)) (i k) (g φ) = D2' x k φ)
    (hM : ∀ φ k, M (g φ) (i k) = M' φ k) (x : Fin 2 → F')
    (hs : ∀ k φ, M φ k ≠ 0 → D2 (fun r => i (x r)) k φ ≠ 0 → (∃ k', i k' = k) ∧ ∃ φ', g φ' = φ) :
    gg2 D2 M (fun r => i (x r)) = gg2 D2' M' x := by
  have hj : Function.Injective fun p : Gp' × F' => (g p.1, i p.2) := fun p q e => Prod.ext (hg (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))
  unfold gg2
  rw [← hj.tsum_eq (f := fun p : Gp × F => M p.1 p.2 * D2 (fun r => i (x r)) p.2 p.1) fun p hp => ?_]
  · exact tsum_congr fun p => by rw [hM, h2]
  · obtain ⟨⟨k, hk⟩, φ, hφ⟩ := hs p.2 p.1 (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)
    exact ⟨(φ, k), Prod.ext hφ hk⟩

theorem gg1_emb (hi : Function.Injective i) (hg : Function.Injective g) (h1 : ∀ a k φ, D1 (i a) (i k) (g φ) = D1' a k φ)
    (hM : ∀ φ k, M (g φ) (i k) = M' φ k) (x : Fin 2 → F')
    (hs : ∀ φ k φ' l, M φ k ≠ 0 → D1 (i (x 0)) k φ' ≠ 0 → M φ' l ≠ 0 → D1 (i (x 1)) l φ ≠ 0 →
      ((∃ k', i k' = k) ∧ ∃ p, g p = φ) ∧ (∃ l', i l' = l) ∧ ∃ p, g p = φ') :
    gg1 D1 M (fun r => i (x r)) = gg1 D1' M' x := by
  have hj : Function.Injective fun p : Gp' × F' × Gp' × F' => (g p.1, i p.2.1, g p.2.2.1, i p.2.2.2) := fun p q e => by
    obtain ⟨e1, e⟩ := Prod.ext_iff.1 e
    obtain ⟨e2, e⟩ := Prod.ext_iff.1 e
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 e
    exact Prod.ext (hg e1) (Prod.ext (hi e2) (Prod.ext (hg e3) (hi e4)))
  unfold gg1
  rw [← hj.tsum_eq (f := fun p : Gp × F × Gp × F => M p.1 p.2.1 * D1 (i (x 0)) p.2.1 p.2.2.1 * (M p.2.2.1 p.2.2.2 * D1 (i (x 1)) p.2.2.2 p.1)) fun p hp => ?_]
  · exact tsum_congr fun p => by rw [hM, h1, hM, h1]
  · have ha := left_ne_zero_of_mul hp
    have hb := right_ne_zero_of_mul hp
    obtain ⟨⟨⟨k, hk⟩, φ, hφ⟩, ⟨l, hl⟩, φ', hφ'⟩ := hs _ _ _ _ (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha) (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)
    exact ⟨(φ, k, φ', l), Prod.ext hφ (Prod.ext hk (Prod.ext hφ' hl))⟩

end Emb

/-! ## The coarse rows of `𝒟` -/

private theorem jCoarse_slice' {l : ℕ} (is : Fin l → FLab N) (s : Fin l → ℝ) :
    jCoarse (∑ r, s r • (Pi.single (cl (is r)).1 (lieBasis N (cl (is r)).2) : JLink → Lie N)) =
      0 + ∑ r, s r • atLink (is r).1 (lieBasis N (is r).2) := by
  funext e
  simp only [jCoarse, cl, zero_add, Finset.sum_apply, Pi.smul_apply, atLink]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : e = (is r).1
  · subst h; simp
  · rw [Pi.single_eq_of_ne (by simpa using h)]; simp [h]

theorem labDeriv_inr (F : Field ℤ (Lie N) → ℝ) {l : ℕ} (is : Fin l → FLab N) :
    labDeriv (fun A : JLink → Lie N => F (jCoarse A)) (fun r => cl (is r)) = dirDeriv F 0 (fun r => (is r).1) fun r => lieBasis N (is r).2 := by
  unfold labDeriv dirDeriv
  simp only [jCoarse_slice']

/-- **The derivatives of `𝒟` at coarse labels** are those of the coarse lattice. -/
theorem jointDker_inr (hb : 0 < b) {l : ℕ} (is : Fin l → FLab N) (n : Fin 3) (e : Link ℤ) (y : Pt ℤ) :
    jointDker b X (fun r => cl (is r)) n (.inr e) (coarseZ b y) = Dker X is n e y := by
  funext α β
  unfold jointDker Dker
  refine congrArg _ (funext fun t => ?_)
  have h : ∀ A : JLink → Lie N, jointDA b X t A (Pi.single (coarseZ b y) (lieBasis N β)) (.inr e) =
      transDA X t (jCoarse A) (Pi.single y (lieBasis N β)) e := fun A => by
    show transDA X t (jCoarse A) (fun y' => (Pi.single (coarseZ b y) (lieBasis N β) : Pt ℤ → Lie N) (coarseZ b y')) e = _
    congr 1
    funext y'
    by_cases q : y' = y
    · subst q; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne q, Pi.single_eq_of_ne fun h => q (Lib.LatticeSym.coarseZ_inj hb h)]
  simp only [h]
  exact labDeriv_inr (fun B => inner ℝ (lieBasis N α) (transDA X t B (Pi.single y (lieBasis N β)) e)) is

/-- A coarse row of `𝒟` sees only the points of `bℤ⁴`. -/
theorem cop_of_coarse {k : Link ℤ} {x : Pt ℤ} (h : (.inr k : JLink) ∈ sJ b x) : coarseZ b (YMFlow.Lib.Misc.cellOf b x) = x := by
  have := Finset.inr_mem_disjSum.1 h
  by_contra q
  rw [if_neg (show ¬CoP b x from q)] at this
  exact absurd this (Finset.notMem_empty _)

/-! ## The splitting -/

/-- The fine and the coarse columns. -/
@[expose] def mF (M : GLab N → JLab N → T3) (φ : GLab N) (k : JLab N) : T3 := match k with
  | (.inl e, α) => M φ (.inl e, α)
  | (.inr _, _) => 0
@[expose] def mC (M : GLab N → JLab N → T3) (φ : GLab N) (k : JLab N) : T3 := match k with
  | (.inl _, _) => 0
  | (.inr e, α) => M φ (.inr e, α)

theorem m_split (M : GLab N → JLab N → T3) (φ : GLab N) (k : JLab N) : M φ k = mF M φ k + mC M φ k := by
  obtain ⟨e | e, α⟩ := k
  · exact (add_zero _).symm
  · exact (zero_add _).symm

theorem mC_ne {M : GLab N → JLab N → T3} {φ : GLab N} {k : JLab N} (h : mC M φ k ≠ 0) : ∃ q : FLab N, cl q = k := by
  obtain ⟨e | e, α⟩ := k
  · exact absurd rfl h
  · exact ⟨(e, α), rfl⟩

theorem mF_ne {M : GLab N → JLab N → T3} {φ : GLab N} {k : JLab N} (h : mF M φ k ≠ 0) : ∃ q : FLab N, Lib.Graphs.jl q = k := by
  obtain ⟨e | e, α⟩ := k
  · exact ⟨(e, α), rfl⟩
  · exact absurd rfl h

theorem gg2_split (hb : 0 < b) (M : GLab N → JLab N → T3) (x : Fin 2 → JLab N) :
    gg2 (jD2 b X) M x = gg2 (jD2 b X) (mF M) x + gg2 (jD2 b X) (mC M) x := by
  unfold gg2
  rw [← ((ghSm hb (mF M)).two x).summable.tsum_add ((ghSm hb (mC M)).two x).summable]
  exact tsum_congr fun p => by rw [m_split M, add_mul]

/-- The cross terms vanish. -/
private theorem cross (hb : 0 < b) {M : GLab N → JLab N → T3} (h0 : ∀ y α k, M (coarseZ b y, α) (Lib.Graphs.jl k) = 0) (a k l : JLab N) (φ φ' : GLab N) :
    mC M φ k * jD1 b X a k φ' * mF M φ' l = 0 := by
  by_contra q
  have q1 := left_ne_zero_of_mul q
  obtain ⟨k', rfl⟩ := mC_ne (left_ne_zero_of_mul q1)
  have q2 := right_ne_zero_of_mul q
  obtain ⟨l', rfl⟩ := mF_ne q2
  obtain ⟨-, h⟩ := dker_supp hb _ _ _ (right_ne_zero_of_mul q1)
  refine q2 ?_
  have e : φ' = (coarseZ b (YMFlow.Lib.Misc.cellOf b φ'.1), φ'.2) := Prod.ext (cop_of_coarse h).symm rfl
  rw [e]
  exact h0 _ _ _

theorem gg1_split (hb : 0 < b) {M : GLab N → JLab N → T3} (h0 : ∀ y α k, M (coarseZ b y, α) (Lib.Graphs.jl k) = 0) (x : Fin 2 → JLab N) :
    gg1 (jD1 b X) M x = gg1 (jD1 b X) (mF M) x + gg1 (jD1 b X) (mC M) x := by
  unfold gg1
  rw [← ((ghSm hb (mF M)).one x).summable.tsum_add ((ghSm hb (mC M)).one x).summable]
  refine tsum_congr fun p => ?_
  have c1 := cross (X := X) hb h0 (x 0) p.2.1 p.2.2.2 p.1 p.2.2.1
  have c2 := cross (X := X) hb h0 (x 1) p.2.2.2 p.2.1 p.2.2.1 p.1
  rw [m_split M p.1, m_split M p.2.2.1]
  linear_combination jD1 b X (x 1) p.2.2.2 p.1 * c1 + jD1 b X (x 0) p.2.1 p.2.2.1 * c2

/-! ## The retained ghosts -/

/-- The derivatives of `𝒟` on one lattice. -/
@[expose] def oD2 (X : Lie N) (x : Fin 2 → FLab N) (k : FLab N) (φ : GLab N) : T3 := T3.mk ((Dker X x).entFG k φ)
@[expose] def oD1 (X : Lie N) (i k : FLab N) (φ : GLab N) : T3 := T3.mk ((Dker X ![i]).entFG k φ)

@[expose] def cGl (b : ℕ) (φ : GLab N) : GLab N := (coarseZ b φ.1, φ.2)

theorem cGl_inj (hb : 0 < b) : Function.Injective (cGl (N := N) b) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Lib.LatticeSym.coarseZ_inj hb h1) h2

theorem cl_inj : Function.Injective (cl (N := N)) := fun _ _ h =>
  Prod.ext (Sum.inr_injective (congrArg (fun p : JLab N => p.1) h)) (congrArg (fun p : JLab N => p.2) h)

theorem fl_inj' : Function.Injective (Lib.Graphs.jl (N := N)) := fun _ _ h =>
  Prod.ext (Sum.inl_injective (congrArg (fun p : JLab N => p.1) h)) (congrArg (fun p : JLab N => p.2) h)

theorem jD2_cl (hb : 0 < b) (x : Fin 2 → FLab N) (k : FLab N) (φ : GLab N) : jD2 b X (fun r => cl (x r)) (cl k) (cGl b φ) = oD2 X x k φ :=
  T3.ext fun n => congrFun (congrFun (jointDker_inr hb x n k.1 φ.1) k.2) φ.2

theorem jD1_cl (hb : 0 < b) (a k : FLab N) (φ : GLab N) : jD1 b X (cl a) (cl k) (cGl b φ) = oD1 X a k φ := by
  have e : (![cl a] : Fin 1 → JLab N) = fun r => cl ((![a] : Fin 1 → FLab N) r) := by funext r; fin_cases r; rfl
  unfold jD1
  rw [e]
  exact T3.ext fun n => congrFun (congrFun (jointDker_inr hb ![a] n k.1 φ.1) k.2) φ.2

theorem jD2_fl (x : Fin 2 → FLab N) (k : FLab N) (φ : GLab N) : jD2 b X (fun r => Lib.Graphs.jl (x r)) (Lib.Graphs.jl k) φ = oD2 (fineX b X) x k φ :=
  T3.ext fun n => congrFun (congrFun (jointDker_inl X b x n k.1 φ.1) k.2) φ.2

theorem jD1_fl (a k : FLab N) (φ : GLab N) : jD1 b X (Lib.Graphs.jl a) (Lib.Graphs.jl k) φ = oD1 (fineX b X) a k φ := by
  have e : (![Lib.Graphs.jl a] : Fin 1 → JLab N) = fun r => Lib.Graphs.jl ((![a] : Fin 1 → FLab N) r) := by funext r; fin_cases r; rfl
  unfold jD1
  rw [e]
  exact T3.ext fun n => congrFun (congrFun (jointDker_inl X b ![a] n k.1 φ.1) k.2) φ.2

theorem cop_rg {a k : JLab N} {φ : GLab N} (hb : 0 < b) (hk : ∃ q : FLab N, cl q = k) (h : jD1 b X a k φ ≠ 0) : ∃ p, cGl b p = φ := by
  obtain ⟨q, rfl⟩ := hk
  obtain ⟨-, h⟩ := dker_supp hb _ _ _ h
  exact ⟨(_, φ.2), Prod.ext (cop_of_coarse h) rfl⟩

/-- **The ghosts of the coarse columns are those of the coarse lattice**, at coarse labels. -/
theorem gg_coarse (hb : 0 < b) {M : GLab N → JLab N → T3} {Nc : GLab N → FLab N → T3} (hM : ∀ φ k, M (cGl b φ) (cl k) = Nc φ k) (x : Fin 2 → FLab N) :
    gg2 (jD2 b X) (mC M) (fun r => cl (x r)) = gg2 (oD2 X) Nc x ∧ gg1 (jD1 b X) (mC M) (fun r => cl (x r)) = gg1 (oD1 X) Nc x := by
  constructor
  · refine gg2_emb (M := mC M) cl_inj (cGl_inj hb) (jD2_cl hb) (fun φ k => hM φ k) x fun k φ h h' => ?_
    obtain ⟨q, rfl⟩ := mC_ne h
    obtain ⟨-, h⟩ := dker_supp hb _ _ _ h'
    exact ⟨⟨q, rfl⟩, (_, φ.2), Prod.ext (cop_of_coarse h) rfl⟩
  · refine gg1_emb (M := mC M) cl_inj (cGl_inj hb) (jD1_cl hb) (fun φ k => hM φ k) x fun φ k φ' l h1 h2 h3 h4 => ?_
    exact ⟨⟨mC_ne h1, cop_rg hb (mC_ne h3) h4⟩, mC_ne h3, cop_rg hb (mC_ne h1) h2⟩

/-- **The ghosts of the fine columns are those of the fine lattice**, at fine labels. -/
theorem gg_fine (M : GLab N → JLab N → T3) (x : Fin 2 → FLab N) :
    gg2 (jD2 b X) (mF M) (fun r => Lib.Graphs.jl (x r)) = gg2 (oD2 (fineX b X)) (fun φ k => M φ (Lib.Graphs.jl k)) x ∧
      gg1 (jD1 b X) (mF M) (fun r => Lib.Graphs.jl (x r)) = gg1 (oD1 (fineX b X)) (fun φ k => M φ (Lib.Graphs.jl k)) x :=
  ⟨gg2_emb fl_inj' (g := id) Function.injective_id jD2_fl (fun _ _ => rfl) x fun _ φ h _ => ⟨mF_ne h, φ, rfl⟩,
    gg1_emb fl_inj' (g := id) Function.injective_id jD1_fl (fun _ _ => rfl) x fun φ _ φ' _ h1 _ h3 _ => ⟨⟨mF_ne h1, φ, rfl⟩, mF_ne h3, φ', rfl⟩⟩

/-- The ghosts of the coarse columns vanish at a fine label, those of the fine columns at a coarse label. -/
theorem gg_supp (hb : 0 < b) (M : GLab N → JLab N → T3) (x : Fin 2 → JLab N) (r : Fin 2) :
    ((¬∃ q : FLab N, cl q = x r) → gg2 (jD2 b X) (mC M) x = 0 ∧ gg1 (jD1 b X) (mC M) x = 0) ∧
      ((¬∃ q : FLab N, Lib.Graphs.jl q = x r) → gg2 (jD2 b X) (mF M) x = 0 ∧ gg1 (jD1 b X) (mF M) x = 0) := by
  have key : ∀ (M' : GLab N → JLab N → T3) (P : JLink → Prop), (∀ φ k, M' φ k ≠ 0 → P k.1) → ¬P (x r).1 →
      gg2 (jD2 b X) M' x = 0 ∧ gg1 (jD1 b X) M' x = 0 := fun M' P hP hx => by
    constructor
    · refine (tsum_congr fun p => ?_).trans tsum_zero
      by_contra q
      exact hx ((dker_supp hb _ _ _ (right_ne_zero_of_mul q)).1 r ▸ hP _ _ (left_ne_zero_of_mul q))
    · refine (tsum_congr fun p => ?_).trans tsum_zero
      by_contra q
      have h1 := left_ne_zero_of_mul q
      have h2 := right_ne_zero_of_mul q
      have e1 : (x 0).1 = p.2.1.1 := (dker_supp hb _ _ _ (right_ne_zero_of_mul h1)).1 0
      have e2 : (x 1).1 = p.2.2.2.1 := (dker_supp hb _ _ _ (right_ne_zero_of_mul h2)).1 0
      have g1 := hP _ _ (left_ne_zero_of_mul h1)
      have g2 := hP _ _ (left_ne_zero_of_mul h2)
      rw [← e1] at g1
      rw [← e2] at g2
      fin_cases r
      exacts [hx g1, hx g2]
  refine ⟨fun h => key _ (fun k => ∃ e, k = .inr e) (fun φ k hk => ?_) fun ⟨e, he⟩ => h ⟨(e, (x r).2), Prod.ext he.symm rfl⟩,
    fun h => key _ (fun k => ∃ e, k = .inl e) (fun φ k hk => ?_) fun ⟨e, he⟩ => h ⟨(e, (x r).2), Prod.ext he.symm rfl⟩⟩
  · obtain ⟨q, rfl⟩ := mC_ne hk; exact ⟨q.1, rfl⟩
  · obtain ⟨q, rfl⟩ := mF_ne hk; exact ⟨q.1, rfl⟩

end YMFlow.M3.Proofs.Ends
