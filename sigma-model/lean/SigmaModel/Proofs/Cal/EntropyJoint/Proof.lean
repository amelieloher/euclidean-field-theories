module

public import SigmaModel.Proofs.Cal.EntropyJoint.Ladder
public import SigmaModel.Statements.Cal.Entropy
public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Cal.Assembly

/-!
# CalEntropyJoint

Target: `CalEntropyJoint.Stmt`, the joint-window stability for `T₀` and `Uₖ` (P2:L4744–4748,
proof L4815 of `l.cal.entropy`). The inputs are `CalEntropyTransfer` (one restoration step,
L4795–4801) and `CalTiltProjection` (entropy and marginals of `T₀` and `Uₖ`, L4712–4721).

`T` and `T₀` have the same coarsest field and are compared by the reverse steps down to depth `k`;
`T₀` and `Uₖ` have the same field at depth `k` and are compared by the forward steps back to the
coarsest level. One more transfer appends the separate cutoff `M^k`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt.TerminalAsm
open SigmaModel.Bg.PathGeometry

namespace SigmaModel.CalEntropyJoint

/-- The levels of depth at most `t`. -/
private abbrev coarse (t : ℕ) (s : Schedule) (l : Fin (s.J+1)) : Prop := depth l ≤ t

/-- The levels of depth between `k-t` and `k`. -/
private abbrev fine (k t : ℕ) (s : Schedule) (l : Fin (s.J+1)) : Prop :=
  k - t ≤ depth l ∧ depth l ≤ k

/-- Pairs with a common law of the coarsest field. -/
private def SameEnd (k : ℕ) (s : Schedule) (hs : s.Valid) (D : Chain s hs)
    (_E : Reference D true) (T S : Measure (Run s true)) : Prop :=
  k ≤ s.J ∧ T.map (Run.v (Fin.last s.J)) = S.map (Run.v (Fin.last s.J))

/-- Pairs with a common law of the field at depth `k`. -/
private def SameDepth (k : ℕ) (s : Schedule) (hs : s.Valid) (D : Chain s hs)
    (_E : Reference D true) (T S : Measure (Run s true)) : Prop :=
  k ≤ s.J ∧ ∀ i : Fin (s.J+1), depth i = k → T.map (Run.v i) = S.map (Run.v i)

/-- The comparison by reverse steps from the common coarsest field. -/
private theorem coarse_small {r : Cal.Rules} (hr : r.Valid) {H : ℝ} {k : ℕ}
    (hT : Transfers r H k) (diam mult : ℕ) :
    Small r H (SameEnd k) (coarse k) diam mult := by
  refine ladder (N := k) hT (SameEnd k) coarse ?_ ?_ k le_rfl diam mult
  · intro diam mult ε hε
    refine ⟨1, one_pos, fun s hs D _ E _ T S _ _ _ _ _ _ hQ m _ _ W hW _ => ?_⟩
    have h0 : gap T S W = 0 := by
      refine gap_single T S W (Fin.last s.J) (fun a l hl => hW a l fun h => hl ?_) hQ.2
      apply Fin.ext
      have h1 := l.isLt
      simp only [coarse, depth] at h
      rw [Fin.val_last]
      omega
    rw [h0, zero_div]
    exact hε.le
  · intro t ht s hs D E hE T S hQ
    have hk : k ≤ s.J := hQ.1
    let i : Fin s.J := ⟨s.J - (t+1), by omega⟩
    have hi : i.val = s.J - (t+1) := rfl
    have hsrc : depth i.succ = t := by
      simp only [depth, Fin.val_succ]
      omega
    have htgt : depth i.castSucc = t+1 := by
      simp only [depth, Fin.val_castSucc]
      omega
    refine ⟨Transition.backward i, ?_, ?_, rfl, rfl, ?_, fun l hl => ?_, ?_⟩
    · change depth i.succ ≤ k
      omega
    · change depth i.castSucc ≤ k
      omega
    · exact hsrc.le
    · change depth l ≤ t ∨ l = i.castSucc
      refine (Nat.le_succ_iff.mp hl).imp id fun h => Fin.ext ?_
      have h1 := l.isLt
      simp only [depth] at h
      rw [Fin.val_castSucc]
      omega
    · refine markov_backward hr hE i (coarse t s) (fun j hj => ?_) hsrc.le
      have h1 := j.isLt
      simp only [coarse, depth] at hj
      rw [Fin.lt_def, Fin.val_castSucc]
      omega

/-- The comparison by forward steps from the common field at depth `k`. -/
private theorem fine_small {r : Cal.Rules} (hr : r.Valid) {H : ℝ} {k : ℕ}
    (hT : Transfers r H k) (diam mult : ℕ) :
    Small r H (SameDepth k) (fine k k) diam mult := by
  refine ladder (N := k) hT (SameDepth k) (fine k) ?_ ?_ k le_rfl diam mult
  · intro diam mult ε hε
    refine ⟨1, one_pos, fun s hs D _ E _ T S _ _ _ _ _ _ hQ m _ _ W hW _ => ?_⟩
    have hk : k ≤ s.J := hQ.1
    let i : Fin (s.J+1) := ⟨s.J - k, by omega⟩
    have hi : depth i = k := by
      change s.J - (s.J - k) = k
      omega
    have h0 : gap T S W = 0 := by
      refine gap_single T S W i (fun a l hl => hW a l fun h => hl ?_) (hQ.2 i hi)
      apply Fin.ext
      have h1 := l.isLt
      simp only [fine, depth] at h
      change l.val = s.J - k
      omega
    rw [h0, zero_div]
    exact hε.le
  · intro t ht s hs D E hE T S hQ
    have hk : k ≤ s.J := hQ.1
    let i : Fin s.J := ⟨s.J - k + t, by omega⟩
    have hi : i.val = s.J - k + t := rfl
    have hsrc : depth i.castSucc = k - t := by
      simp only [depth, Fin.val_castSucc]
      omega
    have htgt : depth i.succ = k - (t+1) := by
      simp only [depth, Fin.val_succ]
      omega
    refine ⟨Transition.forward i, ?_, ?_, rfl, rfl, ?_, fun l hl => ?_, ?_⟩
    · change depth i.castSucc ≤ k
      omega
    · change depth i.succ ≤ k
      omega
    · change k - t ≤ depth i.castSucc ∧ depth i.castSucc ≤ k
      omega
    · change (k - t ≤ depth l ∧ depth l ≤ k) ∨ l = i.succ
      by_cases h : k - t ≤ depth l
      · exact Or.inl ⟨h, hl.2⟩
      · refine Or.inr (Fin.ext ?_)
        have h1 := l.isLt
        have h2 := hl.1
        simp only [depth] at h h2
        rw [Fin.val_succ]
        omega
    · refine markov_forward hr hE i (fine k t s) fun j hj => ?_
      have h1 := j.isLt
      have h2 := hj.1
      simp only [depth] at h2
      rw [Fin.le_def, Fin.val_castSucc]
      omega

/-- The appended cutoff `M^k`, P2:L4815: one more transfer after the visited levels. -/
private theorem append_step {r : Cal.Rules} {H C c Cs : ℝ} {k diam mult rad : ℕ}
    (hb : FwdBound r H k diam mult rad C c Cs)
    {s : Schedule} {hs : s.Valid} {D : Chain s hs} (hH : s.H = H)
    {E : Reference D true} (hE : E.Valid r) (i : Fin (s.J+1)) (hi : depth i = k)
    (T S : Measure (Run s true)) [IsProbabilityMeasure T] [IsProbabilityMeasure S]
    (hT : T ≪ E.P) (hS : S ≪ E.P) (hTf : klDiv T E.P ≠ ∞) (hSf : klDiv S E.P ≠ ∞)
    {m : ℕ} (hm : 0 < m) (A : Fin m → JointWindows s true i)
    (hA : JointWindows.valid A diam mult) :
    ∃ W' : Fin m → Windows s, (∀ a l, ¬ depth l ≤ k → W' a l = ∅) ∧
      Good (diam + 2*(2*rad)) ((2*(2*rad)+1)^2 * mult) W' ∧
      (∑ a, (Bg.tv (T.map ((A a).read E)) (S.map ((A a).read E))).toReal) / m ≤
        gap T S W' / m + C * Real.exp (-c*rad) +
          Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m) := by
  have : NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1))) :=
    s.levelNeZero hs true (Fin.last s.J)
  let W : Fin m → Windows s := fun a l => if h : i ≤ l then (A a).1 ⟨l, h⟩ else ∅
  have hWj : ∀ a (j : {j : Fin (s.J+1) // i ≤ j}), W a j.val = (A a).1 j := fun a j =>
    dite_eq_left j.2
  have hWlow : ∀ a l, ¬ i ≤ l → W a l = ∅ := fun a l h => dite_eq_right h
  -- the windows of all the joint fields, including the appended one
  let V : Fin m → Windows s := fun a => Function.update (W a) i (W a i ∪ (A a).2)
  have hVi : ∀ a, V a i = W a i ∪ (A a).2 := fun a => Function.update_self _ _ _
  have hVo : ∀ a l, l ≠ i → V a l = W a l := fun a l h => Function.update_of_ne h _ _
  have hWV : ∀ a l, W a l ⊆ V a l := by
    intro a l x hx
    by_cases h : l = i
    · subst h
      rw [hVi]
      exact Finset.mem_union_left _ hx
    · rwa [hVo a l h]
  have hAV : ∀ a, (A a).2 ⊆ V a i := fun a x hx => by
    rw [hVi]
    exact Finset.mem_union_right _ hx
  have hproj : ∀ a, proj (V a) = (A a).project := by
    intro a
    ext y
    constructor
    · intro hy
      obtain ⟨l, x, hx, rfl⟩ := mem_proj.mp hy
      have hW : ∀ x' : s.LevelSite true l, x' ∈ W a l → top s l x' ∈ (A a).project := by
        intro x' hx'
        by_cases h : i ≤ l
        · have e : W a l = (A a).1 ⟨l, h⟩ := hWj a ⟨l, h⟩
          rw [e] at hx'
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨⟨l, h⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ hx'⟩)
        · rw [hWlow a l h] at hx'
          simp at hx'
      by_cases h : l = i
      · subst h
        rw [hVi] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hW x hx
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
      · rw [hVo a l h] at hx
        exact hW x hx
    · intro hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
        refine mem_proj.mpr ⟨j.val, x, hWV a j.val ?_, rfl⟩
        rw [hWj]
        exact hx
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact mem_proj.mpr ⟨i, x, hAV a hx, rfl⟩
  have hV : Good diam mult V := by
    unfold Good
    simp only [hproj]
    exact hA
  let tr : Transition s := Transition.append i false
  let B : Fin m → Finset (s.LevelSite true i) := fun a => fill hs (V a) i
  have hBne : ∀ a, (B a).Nonempty := fun a => fill_nonempty hs _ _ (hV.1 a).1
  have hB : tr.windowsValid true B diam mult :=
    fill_valid tr hV B hBne fun a x hx => top_fill hs _ _ x hx
  have hAB : ∀ a, (A a).2 ⊆ B a := fun a => (hAV a).trans (subset_fill hs _ _)
  let I : Fin m → Finset (s.LevelSite true i) := fun a => tr.inputWindow hs true (B a) (2*rad)
  let W' : Fin m → Windows s := fun a => Function.update (W a) i (W a i ∪ I a)
  have hW'i : ∀ a, W' a i = W a i ∪ I a := fun a => Function.update_self _ _ _
  have hW'o : ∀ a l, l ≠ i → W' a l = W a l := fun a l h => Function.update_of_ne h _ _
  have hWW' : ∀ a l, W a l ⊆ W' a l := by
    intro a l x hx
    by_cases h : l = i
    · subst h
      rw [hW'i]
      exact Finset.mem_union_left _ hx
    · rwa [hW'o a l h]
  have hIW' : ∀ a, I a ⊆ W' a i := fun a x hx => by
    rw [hW'i]
    exact Finset.mem_union_right _ hx
  have hW' : Good (diam + 2*(2*rad)) ((2*(2*rad)+1)^2 * mult) W' := by
    refine good_enlarge hV (fun a => ?_) (fun a y hy => ?_)
    · obtain ⟨x, hx⟩ := inputWindow_nonempty hs tr (B a) (2*rad) (hBne a)
      exact ⟨_, mem_proj.mpr ⟨i, x, hIW' a hx, rfl⟩⟩
    · obtain ⟨l, x, hx, rfl⟩ := mem_proj.mp hy
      have old : ∀ x' : s.LevelSite true l, x' ∈ W a l →
          ∃ z ∈ proj (V a), siteDist (top s l x') z ≤ 2*rad := by
        intro x' hx'
        refine ⟨_, mem_proj.mpr ⟨l, x', hWV a l hx', rfl⟩, ?_⟩
        rw [(dist_zero_iff _ _).mpr rfl]
        exact Nat.zero_le _
      by_cases h : l = i
      · subst h
        rw [hW'i] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact old x hx
        · obtain ⟨v, hv, hd⟩ := top_inputWindow hs tr (B a) (2*rad) x hx
          exact ⟨_, top_fill hs _ _ v hv, hd⟩
      · rw [hW'o a l h] at hx
        exact old x hx
  refine ⟨W', fun a l hl => ?_, hW', ?_⟩
  · have hlt : ¬ i ≤ l := by
      intro h
      have h1 : i.val ≤ l.val := h
      simp only [depth] at hl hi
      omega
    have hne : l ≠ i := fun h => hlt h.ge
    rw [hW'o a l hne, hWlow a l hlt]
  -- the transfer
  obtain ⟨cK, -, hpieces⟩ := hE.2.2.1
  have hout : Measurable (output (R := s.sideAt true i) (K := s.mesh) E.samplers) :=
    CalRestrictedCoupling.measurable_samplerOutput hs.2.2.2.1 hpieces
  let keep : (a : Fin m) → Fields s → ((j : {j : Fin (s.J+1) // i ≤ j}) →
      Config ((A a).1 j) s.n) := fun a ζ j => restrictField ((A a).1 j) (ζ j.val)
  have hkeep : ∀ a, Measurable (keep a) := fun a =>
    Measurable.of_eval fun j => (measurable_restrict _).comp (measurable_pi_apply j.val)
  have hmarkov : E.P.map (fun z => ((tr.input E z, fields z), tr.result E z)) =
      (E.P.map fun z => (tr.input E z, fields z)) ⊗ₘ
        ((tr.kernel E).comap Prod.fst measurable_fst) := markov_append hE i hout
  have h := hb s hs D hH E hE tr hi.le hi.le m hm B hB _ fields measurable_fields hmarkov _
    keep hkeep T S inferInstance inferInstance hT hS hTf hSf
  have hin : tr.input E = Run.v i := rfl
  have hres : tr.result E = Run.M E.samplers i := rfl
  simp only [hin, hres] at h
  have hM : Measurable fun z : Run s true => z.M E.samplers i :=
    hout.comp ((measurable_pi_apply i).comp measurable_snd.snd)
  have hread : (∑ a, (Bg.tv (T.map ((A a).read E)) (S.map ((A a).read E))).toReal) ≤
      ∑ a, (Bg.tv
        (T.map fun z => (keep a (fields z), restrictField (B a) (z.M E.samplers i)))
        (S.map fun z => (keep a (fields z), restrictField (B a) (z.M E.samplers i)))).toReal := by
    refine Finset.sum_le_sum fun a _ => ?_
    let g : ((j : {j : Fin (s.J+1) // i ≤ j}) → Config ((A a).1 j) s.n) × Config (B a) s.n →
        ((j : {j : Fin (s.J+1) // i ≤ j}) → Config ((A a).1 j) s.n) × Config (A a).2 s.n :=
      fun q => (q.1, fun x => q.2 ⟨x.val, hAB a x.2⟩)
    have hg : Measurable g :=
      measurable_fst.prodMk (Measurable.of_eval fun x =>
        (measurable_pi_apply _).comp measurable_snd)
    exact tv_factor T S (((hkeep a).comp measurable_fields).prodMk
      ((measurable_restrict _).comp hM)) hg rfl
  have hinp : (∑ a, (Bg.tv
        (T.map fun z => (keep a (fields z), restrictField (I a) (z.v i)))
        (S.map fun z => (keep a (fields z), restrictField (I a) (z.v i)))).toReal) ≤
      gap T S W' := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hsub : ∀ j : {j : Fin (s.J+1) // i ≤ j}, (A a).1 j ⊆ W' a j.val := fun j x hx => by
      refine hWW' a j.val ?_
      rw [hWj]
      exact hx
    let g : ((l : Fin (s.J+1)) → Config (W' a l) s.n) →
        ((j : {j : Fin (s.J+1) // i ≤ j}) → Config ((A a).1 j) s.n) × Config (I a) s.n :=
      fun ρ => (fun j x => ρ j.val ⟨x.val, hsub j x.2⟩, fun x => ρ i ⟨x.val, hIW' a x.2⟩)
    have hg : Measurable g :=
      (Measurable.of_eval fun j => Measurable.of_eval fun x =>
        (measurable_pi_apply _).comp (measurable_pi_apply j.val)).prodMk
      (Measurable.of_eval fun x => (measurable_pi_apply _).comp (measurable_pi_apply i))
    exact tv_factor T S (measurable_read (W' a)) hg rfl
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine (div_le_div_of_nonneg_right hread hm').trans (h.trans ?_)
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right hinp hm') le_rfl) le_rfl

end SigmaModel.CalEntropyJoint

namespace SigmaModel

open Compact Stiff Cal CalEntropyJoint SigmaModel.Tilt.TerminalAsm

/-- Joint-window stability for `T₀` and `Uₖ`, P2:L4744–4748, L4815. -/
theorem CalEntropyJoint.proof_of (transfer : CalEntropyTransfer.Stmt.{0,0})
    (projection : CalTiltProjection.Stmt) : CalEntropyJoint.Stmt := by
  refine Cal.forLargeRules_mono (fun r hr h => ?_) transfer
  obtain ⟨H₀, hH₀, h⟩ := h
  refine ⟨H₀, hH₀, fun H hH k diam mult ε hε => ?_⟩
  have hT : Transfers r H k := fun d e => h H hH k d e
  obtain ⟨C, c, _, hc, hrad⟩ := hT diam mult
  have he : (0 : ℝ) < ε/3 := by positivity
  have he' : (0 : ℝ) < ε/6 := by positivity
  obtain ⟨rad, hrad1, herr⟩ := exists_radius C c (ε/3) hc he
  obtain ⟨Cs, hCs, hb⟩ := hrad rad hrad1
  obtain ⟨δ₁, hδ₁, h₁⟩ := coarse_small hr hT (diam + 2*(2*rad))
    ((2*(2*rad)+1)^2 * mult) (ε/6) he'
  obtain ⟨δ₂, hδ₂, h₂⟩ := fine_small hr hT (diam + 2*(2*rad))
    ((2*(2*rad)+1)^2 * mult) (ε/6) he'
  obtain ⟨ε₁, hε₁, hsq⟩ := exists_entropy Cs (ε/3) hCs he
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ 2*δ ≤ δ₁ ∧ 2*δ ≤ δ₂ ∧ 2*δ ≤ ε₁ := by
    refine ⟨min δ₁ (min δ₂ ε₁) / 2, half_pos (lt_min hδ₁ (lt_min hδ₂ hε₁)), ?_⟩
    have h1 := min_le_left δ₁ (min δ₂ ε₁)
    have h2 := min_le_right δ₁ (min δ₂ ε₁)
    have h3 := min_le_left δ₂ ε₁
    have h4 := min_le_right δ₂ ε₁
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨1, H, δ, one_pos, le_rfl, hδ, ?_⟩
  intro s hs D hsH _ E hE i hi m hm A hA T hTp hTac hkl S hS
  have hm0 : 0 < m := hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  obtain ⟨hp0, hpU, hac0, hacU, hend, hlev, -, hkl0, hklU⟩ :=
    projection r s hs D E hE T hTp hTac i
  have hTf : klDiv T E.P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have h0f : klDiv (E.T0 T) E.P ≠ ∞ := ne_top_of_le_ne_top hTf hkl0
  have hUf : klDiv (E.Uk i T) E.P ≠ ∞ := ne_top_of_le_ne_top hTf hklU
  have hkT : (klDiv T E.P).toReal ≤ δ*m :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hδ.le hm'.le) hkl
  have hk0 := (ENNReal.toReal_mono hTf hkl0).trans hkT
  have hkU := (ENNReal.toReal_mono hTf hklU).trans hkT
  have hk : k ≤ s.J := by
    unfold depth at hi
    omega
  have hSp : IsProbabilityMeasure S := by rcases hS with rfl | rfl <;> assumption
  have hSac : S ≪ E.P := by rcases hS with rfl | rfl <;> assumption
  have hSf : klDiv S E.P ≠ ∞ := by rcases hS with rfl | rfl <;> assumption
  have hkS : (klDiv S E.P).toReal ≤ δ*m := by rcases hS with rfl | rfl <;> assumption
  obtain ⟨W, hsupp, hW, hle⟩ :=
    append_step hb hsH hE i hi T S hTac hSac hTf hSf hm0 A hA
  have h2δ : ∀ a b : ℝ, a ≤ δ*m → b ≤ δ*m → ∀ d : ℝ, 2*δ ≤ d → a + b ≤ d*m := by
    intro a b ha hb' d hd
    have := mul_le_mul_of_nonneg_right hd hm'.le
    linarith
  have hsqrt : Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m) ≤ ε/3 := by
    refine le_trans (Real.sqrt_le_sqrt ?_) hsq
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hm').mpr (h2δ _ _ hkT hkS _ hδ3)) hCs.le
  -- `T` against `T₀`
  have hfirst : gap T (E.T0 T) W / m ≤ ε/6 :=
    h₁ s hs D hsH E hE T (E.T0 T) hTp hp0 hTac hac0 hTf h0f ⟨hk, hend.symm⟩ m hm0
      (h2δ _ _ hkT hk0 _ hδ1) W hsupp hW
  have hgap : gap T S W / m ≤ ε/3 := by
    rcases hS with rfl | rfl
    · linarith
    -- `T₀` against `Uₖ`
    have hsecond : gap (E.T0 T) (E.Uk i T) W / m ≤ ε/6 := by
      refine h₂ s hs D hsH E hE (E.T0 T) (E.Uk i T) hp0 hpU hac0 hacU h0f hUf ⟨hk, ?_⟩ m hm0
        (h2δ _ _ hk0 hkU _ hδ2) W (fun a l hl => hsupp a l fun h => hl ⟨by omega, h⟩) hW
      intro j hj
      have hji : j = i := by
        apply Fin.ext
        have h1 := j.isLt
        have h2 := i.isLt
        unfold depth at hi hj
        omega
      rw [hji, hlev]
    have htri := gap_triangle T (E.T0 T) (E.Uk i T) W
    have := div_le_div_of_nonneg_right htri hm'.le
    rw [add_div] at this
    linarith
  linarith

end SigmaModel
