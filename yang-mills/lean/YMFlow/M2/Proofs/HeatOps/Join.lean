module

public import YMFlow.M2.Proofs.HeatOps.Basic
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Poly.Poly02
public import YMFlow.Lib.Series.Series02

/-!
# x.heatops: the join estimate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The weight `e^{r|x-y|}|Γ(x,y)|` on the fine slots, `0` elsewhere. -/
def wGam {Fi Co R : Type} [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ) (Γ : Fi → Fi → ℝ) :
    Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞
  | Sum.inl x, Sum.inl y => ENNReal.ofReal (Real.exp (r * pdist (pos (Sum.inl x)) (pos (Sum.inl y)))) * ‖Γ x y‖ₑ
  | _, _ => 0

/-- The weight `e^{r diam}` of a tuple of slots. -/
abbrev ew {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ} (u : Fin d → X × LieIdx N) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (r * posDiam pos (fun k => (u k).1)))

/-- **The pair bound**: the anchored first factor, the weight between the first slots, the second factor. -/
theorem pair_bound {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {m₁ m₂ : ℕ}
    (Φ₁ : (Fin (m₁ + 1) → X × LieIdx N) → ℝ≥0∞) (Φ₂ : (Fin (m₂ + 1) → X × LieIdx N) → ℝ≥0∞)
    (W : X → X → ℝ≥0∞) (x : X) (j : Fin (m₁ + 1)) :
    ∑' q : {a : Fin (m₁ + 1) → X × LieIdx N // (a j).1 = x} × (Fin (m₂ + 1) → X × LieIdx N),
      ew pos r q.1.1 * Φ₁ q.1.1 * W (q.1.1 0).1 (q.2 0).1 * (ew pos r q.2 * Φ₂ q.2) ≤
        Lib.Series.anch pos r Φ₁ x j * (⨆ u, ∑' v, W u v) * ⨆ y, Lib.Series.anch pos r Φ₂ y 0 := by
  rw [ENNReal.tsum_prod', ← tsum_sub_eq_anch pos r Φ₁ x j, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  simp only [mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine mul_le_mul_right (mul_le_mul_right ?_ (Φ₁ a.1)) (ew pos r a.1)
  rw [tsum_fiber (fun c => W (a.1 0).1 (c 0).1 * (ew pos r c * Φ₂ c)) 0]
  calc ∑' y, ∑' c : {c : Fin (m₂ + 1) → X × LieIdx N // (c 0).1 = y}, W (a.1 0).1 (c.1 0).1 * (ew pos r c.1 * Φ₂ c.1)
      = ∑' y, W (a.1 0).1 y * Lib.Series.anch pos r Φ₂ y 0 := by
        refine tsum_congr fun y => ?_
        rw [← tsum_sub_eq_anch pos r Φ₂ y 0, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        rw [c.2]
    _ ≤ ∑' y, W (a.1 0).1 y * ⨆ y, Lib.Series.anch pos r Φ₂ y 0 :=
        ENNReal.tsum_le_tsum fun y => mul_le_mul_right (le_iSup (fun y => Lib.Series.anch pos r Φ₂ y 0) y) _
    _ = (∑' y, W (a.1 0).1 y) * ⨆ y, Lib.Series.anch pos r Φ₂ y 0 := ENNReal.tsum_mul_right
    _ ≤ (⨆ u, ∑' v, W u v) * ⨆ y, Lib.Series.anch pos r Φ₂ y 0 :=
        mul_le_mul_left (le_iSup (fun u => ∑' v, W u v) _) _

/-- The two tuples of a join summand. -/
def jPair {Fi Co : Type} {p p' d : ℕ} (h : p + p' = d) (s : Fin d → MSlot Fi Co N) (t : Fi × Fi × LieIdx N) :
    (Fin (p + 1) → MSlot Fi Co N) × (Fin (p' + 1) → MSlot Fi Co N) :=
  (Fin.cons (Sum.inl t.1, t.2.2) (splitL h s), Fin.cons (Sum.inl t.2.1, t.2.2) (splitR h s))

theorem jPair_injective {Fi Co : Type} {p p' d : ℕ} (h : p + p' = d) :
    Injective fun q : (Fin d → MSlot Fi Co N) × (Fi × Fi × LieIdx N) => jPair h q.1 q.2 := by
  rintro ⟨s, x, y, α⟩ ⟨s', x', y', α'⟩ he
  simp only [jPair, Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  have a0 := congrFun h1 0
  have c0 := congrFun h2 0
  simp only [Fin.cons_zero, Prod.mk.injEq, Sum.inl.injEq] at a0 c0
  obtain ⟨rfl, rfl⟩ := a0
  obtain ⟨rfl, -⟩ := c0
  have hs : s = s' := by
    funext k
    rcases Lib.Misc.fin_split h k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa [splitL] using congrFun h1 i.succ
    · simpa [splitR] using congrFun h2 i.succ
  rw [hs]

theorem posDiam_join_le {Fi Co R : Type} [CommRing R] [CoordAbs R] [CoordAbsLaws R] (pos : Fi ⊕ Co → Pt R)
    {p p' d : ℕ} (h : p + p' = d) (s : Fin d → MSlot Fi Co N) (t : Fi × Fi × LieIdx N) :
    posDiam pos (fun k => (s k).1) ≤ posDiam pos (fun k => ((jPair h s t).1 k).1) +
      pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)) + posDiam pos (fun k => ((jPair h s t).2 k).1) := by
  set A := posDiam pos (fun k => ((jPair h s t).1 k).1)
  set C := posDiam pos (fun k => ((jPair h s t).2 k).1)
  set P := pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1))
  have hA : ∀ a b : Fin (p + 1), pdist (pos ((jPair h s t).1 a).1) (pos ((jPair h s t).1 b).1) ≤ A :=
    fun a b => Lib.LatticeSym.pdist_le_posDiam pos (fun k => ((jPair h s t).1 k).1) a b
  have hC : ∀ a b : Fin (p' + 1), pdist (pos ((jPair h s t).2 a).1) (pos ((jPair h s t).2 b).1) ≤ C :=
    fun a b => Lib.LatticeSym.pdist_le_posDiam pos (fun k => ((jPair h s t).2 k).1) a b
  have eL : ∀ i, (s (Fin.cast h (Fin.castAdd p' i))).1 = ((jPair h s t).1 i.succ).1 := fun i => by
    simp [jPair, splitL]
  have eR : ∀ i, (s (Fin.cast h (Fin.natAdd p i))).1 = ((jPair h s t).2 i.succ).1 := fun i => by
    simp [jPair, splitR]
  have e0L : ((jPair h s t).1 0).1 = Sum.inl t.1 := by simp [jPair]
  have e0R : ((jPair h s t).2 0).1 = Sum.inl t.2.1 := by simp [jPair]
  have cross : ∀ (a : Fin (p + 1)) (c : Fin (p' + 1)),
      pdist (pos ((jPair h s t).1 a).1) (pos ((jPair h s t).2 c).1) ≤ A + P + C := by
    intro a c
    have h1 := Lib.LatticeSym.pdist_triangle_HeatOps (pos ((jPair h s t).1 a).1) (pos (Sum.inl t.1)) (pos ((jPair h s t).2 c).1)
    have h2 := Lib.LatticeSym.pdist_triangle_HeatOps (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)) (pos ((jPair h s t).2 c).1)
    have h3 := hA a 0
    have h4 := hC 0 c
    rw [e0L] at h3
    rw [e0R] at h4
    omega
  refine Lib.Poly.posDiam_le pos _ fun k l => ?_
  rcases Lib.Misc.fin_split h k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases Lib.Misc.fin_split h l with ⟨i', rfl⟩ | ⟨i', rfl⟩
  · rw [eL, eL]; have := hA i.succ i'.succ; omega
  · rw [eL, eR]; exact cross _ _
  · rw [eR, eL, Lib.LatticeSym.pdist_comm'_HeatOps]; exact cross _ _
  · rw [eR, eR]; have := hC i.succ i'.succ; omega

/-- The absolute sum of a join at a tuple. -/
def jAbs {Fi Co : Type} (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) (s : Fin d → MSlot Fi Co N) : ℝ≥0∞ :=
  ∑' t : Fi × Fi × LieIdx N, ‖joinTerm Γ h F G s t‖ₑ

theorem join_summand_le {Fi Co R : Type} [CommRing R] [CoordAbs R] [CoordAbsLaws R] (pos : Fi ⊕ Co → Pt R)
    {r : ℝ} (hr : 0 ≤ r) (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) (s : Fin d → MSlot Fi Co N) (t : Fi × Fi × LieIdx N) :
    ew pos r s * ‖joinTerm Γ h F G s t‖ₑ ≤
      ew pos r (jPair h s t).1 * ‖F (jPair h s t).1‖ₑ *
        wGam pos r Γ ((jPair h s t).1 0).1 ((jPair h s t).2 0).1 *
        (ew pos r (jPair h s t).2 * ‖G (jPair h s t).2‖ₑ) := by
  have hd := posDiam_join_le pos h s t
  have he : ew pos r s ≤ ew pos r (jPair h s t).1 *
      ENNReal.ofReal (Real.exp (r * pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)))) * ew pos r (jPair h s t).2 := by
    simp only [ew]
    rw [← Lib.Misc.ofReal_exp_add, ← Lib.Misc.ofReal_exp_add, ← mul_add, ← mul_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr))
    exact_mod_cast hd
  have e0 : wGam pos r Γ ((jPair h s t).1 0).1 ((jPair h s t).2 0).1 =
      ENNReal.ofReal (Real.exp (r * pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)))) * ‖Γ t.1 t.2.1‖ₑ := by
    simp [jPair, wGam]
  rw [e0]
  simp only [joinTerm, enorm_mul]
  calc ew pos r s * (‖Γ t.1 t.2.1‖ₑ * ‖F (Fin.cons (Sum.inl t.1, t.2.2) (splitL h s))‖ₑ *
        ‖G (Fin.cons (Sum.inl t.2.1, t.2.2) (splitR h s))‖ₑ)
      ≤ ew pos r (jPair h s t).1 * ENNReal.ofReal (Real.exp (r * pdist (pos (Sum.inl t.1))
          (pos (Sum.inl t.2.1)))) * ew pos r (jPair h s t).2 * (‖Γ t.1 t.2.1‖ₑ *
          ‖F (Fin.cons (Sum.inl t.1, t.2.2) (splitL h s))‖ₑ *
          ‖G (Fin.cons (Sum.inl t.2.1, t.2.2) (splitR h s))‖ₑ) := mul_le_mul_left he _
    _ = _ := by simp only [jPair]; ring

/-- The anchored sum of a join as a sum over the triples `((es, α), t)`. -/
theorem anch_jAbs_eq {Fi Co R : Type} [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ)
    (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1)) (G : MKern Fi Co N (p' + 1))
    (x : Fi ⊕ Co) (i : Fin d) :
    Lib.Series.anch pos r (jAbs Γ h F G) x i = ∑' q : ({es : Fin d → Fi ⊕ Co // es i = x} × (Fin d → LieIdx N)) ×
      (Fi × Fi × LieIdx N), ew pos r (fun k => (q.1.1.1 k, q.1.2 k)) *
        ‖joinTerm Γ h F G (fun k => (q.1.1.1 k, q.1.2 k)) q.2‖ₑ := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine tsum_congr fun es => ?_
  rw [tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [jAbs, ← ENNReal.tsum_mul_left]

theorem wGam_row_le {Fi Co R : Type} [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ)
    (Γ : Fi → Fi → ℝ) : (⨆ u, ∑' v, wGam pos r Γ u v) ≤ lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) r Γ := by
  refine iSup_le fun u => ?_
  rcases u with x | c
  · have hs : Function.support (wGam pos r Γ (Sum.inl x)) ⊆ Set.range (Sum.inl : Fi → Fi ⊕ Co) := by
      intro v hv
      rcases v with y | c
      · exact ⟨y, rfl⟩
      · exact absurd rfl hv
    rw [← Sum.inl_injective.tsum_eq hs]
    exact (le_iSup (fun x => ∑' y, ENNReal.ofReal (Real.exp (r * pdist ((pos ∘ Sum.inl) x)
      ((pos ∘ Sum.inl) y))) * (‖Γ x y‖₊ : ℝ≥0∞)) x).trans (le_max_left _ _)
  · simp [wGam]

theorem wGam_col_le {Fi Co R : Type} [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ)
    (Γ : Fi → Fi → ℝ) : (⨆ u, ∑' v, wGam pos r Γ v u) ≤ lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) r Γ := by
  refine iSup_le fun u => ?_
  rcases u with y | c
  · have hs : Function.support (fun v => wGam pos r Γ v (Sum.inl y)) ⊆
        Set.range (Sum.inl : Fi → Fi ⊕ Co) := by
      intro v hv
      rcases v with x | c
      · exact ⟨x, rfl⟩
      · exact absurd rfl hv
    rw [← Sum.inl_injective.tsum_eq hs]
    exact (le_iSup (fun y => ∑' x, ENNReal.ofReal (Real.exp (r * pdist ((pos ∘ Sum.inl) x)
      ((pos ∘ Sum.inl) y))) * (‖Γ x y‖₊ : ℝ≥0∞)) y).trans (le_max_right _ _)
  · simp only [wGam]
    simp

theorem iSup_anch_le {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {m : ℕ}
    (F : (Fin (m + 1) → X × LieIdx N) → ℝ) :
    (⨆ y, Lib.Series.anch pos r (fun u => ‖F u‖ₑ) y 0) ≤ kernANorm pos r F :=
  iSup_le fun y => Lib.Series.anch_le_kernANorm pos r F y 0

/-- **The join estimate** in absolute form, at every anchor. -/
theorem anch_jAbs_le {Fi Co R : Type} [CommRing R] [CoordAbs R] [CoordAbsLaws R] (pos : Fi ⊕ Co → Pt R)
    {r : ℝ} (hr : 0 ≤ r) (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) (x : Fi ⊕ Co) (i : Fin d) :
    Lib.Series.anch pos r (jAbs Γ h F G) x i ≤
      lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) r Γ * kernANorm pos r F * kernANorm pos r G := by
  rw [anch_jAbs_eq]
  rcases Lib.Misc.fin_split h i with ⟨i0, rfl⟩ | ⟨i0, rfl⟩
  · let φ : ({es : Fin d → Fi ⊕ Co // es (Fin.cast h (Fin.castAdd p' i0)) = x} × (Fin d → LieIdx N)) ×
        (Fi × Fi × LieIdx N) → {a : Fin (p + 1) → MSlot Fi Co N // (a i0.succ).1 = x} ×
          (Fin (p' + 1) → MSlot Fi Co N) := fun q =>
      (⟨(jPair h (fun k => (q.1.1.1 k, q.1.2 k)) q.2).1, by simp [jPair, splitL, q.1.1.2]⟩,
        (jPair h (fun k => (q.1.1.1 k, q.1.2 k)) q.2).2)
    have hφ : Injective φ := by
      rintro ⟨⟨es, α⟩, t⟩ ⟨⟨es', α'⟩, t'⟩ he
      have hB := congrArg (fun q => q.2) he
      have hA := congrArg (fun q => q.1.1) he
      have he' : jPair h (fun k => (es.1 k, α k)) t = jPair h (fun k => (es'.1 k, α' k)) t' :=
        Prod.ext hA hB
      have := jPair_injective (N := N) (Fi := Fi) (Co := Co) h (a₁ := (fun k => (es.1 k, α k), t))
        (a₂ := (fun k => (es'.1 k, α' k), t')) he'
      simp only [Prod.mk.injEq] at this
      obtain ⟨hs, rfl⟩ := this
      have e1 : es = es' := Subtype.ext (funext fun k => congrArg Prod.fst (congrFun hs k))
      have e2 : α = α' := funext fun k => congrArg Prod.snd (congrFun hs k)
      rw [e1, e2]
    calc _ ≤ ∑' q, (fun q : {a : Fin (p + 1) → MSlot Fi Co N // (a i0.succ).1 = x} ×
            (Fin (p' + 1) → MSlot Fi Co N) => ew pos r q.1.1 * ‖F q.1.1‖ₑ *
            wGam pos r Γ (q.1.1 0).1 (q.2 0).1 * (ew pos r q.2 * ‖G q.2‖ₑ)) (φ q) :=
          ENNReal.tsum_le_tsum fun q => join_summand_le pos hr Γ h F G _ _
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hφ _
      _ ≤ _ := pair_bound pos r (fun u => ‖F u‖ₑ) (fun u => ‖G u‖ₑ) (wGam pos r Γ) x i0.succ
      _ ≤ kernANorm pos r F * lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) r Γ * kernANorm pos r G :=
          mul_le_mul' (mul_le_mul' (Lib.Series.anch_le_kernANorm pos r F x _) (wGam_row_le pos r Γ))
            (iSup_anch_le pos r G)
      _ = _ := by ring
  · let φ : ({es : Fin d → Fi ⊕ Co // es (Fin.cast h (Fin.natAdd p i0)) = x} × (Fin d → LieIdx N)) ×
        (Fi × Fi × LieIdx N) → {a : Fin (p' + 1) → MSlot Fi Co N // (a i0.succ).1 = x} ×
          (Fin (p + 1) → MSlot Fi Co N) := fun q =>
      (⟨(jPair h (fun k => (q.1.1.1 k, q.1.2 k)) q.2).2, by simp [jPair, splitR, q.1.1.2]⟩,
        (jPair h (fun k => (q.1.1.1 k, q.1.2 k)) q.2).1)
    have hφ : Injective φ := by
      rintro ⟨⟨es, α⟩, t⟩ ⟨⟨es', α'⟩, t'⟩ he
      have hB := congrArg (fun q => q.2) he
      have hA := congrArg (fun q => q.1.1) he
      have he' : jPair h (fun k => (es.1 k, α k)) t = jPair h (fun k => (es'.1 k, α' k)) t' :=
        Prod.ext hB hA
      have := jPair_injective (N := N) (Fi := Fi) (Co := Co) h (a₁ := (fun k => (es.1 k, α k), t))
        (a₂ := (fun k => (es'.1 k, α' k), t')) he'
      simp only [Prod.mk.injEq] at this
      obtain ⟨hs, rfl⟩ := this
      have e1 : es = es' := Subtype.ext (funext fun k => congrArg Prod.fst (congrFun hs k))
      have e2 : α = α' := funext fun k => congrArg Prod.snd (congrFun hs k)
      rw [e1, e2]
    calc _ ≤ ∑' q, (fun q : {a : Fin (p' + 1) → MSlot Fi Co N // (a i0.succ).1 = x} ×
            (Fin (p + 1) → MSlot Fi Co N) => ew pos r q.1.1 * ‖G q.1.1‖ₑ *
            (fun u v => wGam pos r Γ v u) (q.1.1 0).1 (q.2 0).1 * (ew pos r q.2 * ‖F q.2‖ₑ)) (φ q) := by
          refine ENNReal.tsum_le_tsum fun q => (join_summand_le pos hr Γ h F G _ _).trans (le_of_eq ?_)
          simp only [φ]
          ring
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hφ _
      _ ≤ _ := pair_bound pos r (fun u => ‖G u‖ₑ) (fun u => ‖F u‖ₑ) (fun u v => wGam pos r Γ v u) x i0.succ
      _ ≤ kernANorm pos r G * lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) r Γ * kernANorm pos r F :=
          mul_le_mul' (mul_le_mul' (Lib.Series.anch_le_kernANorm pos r G x _) (wGam_col_le pos r Γ))
            (iSup_anch_le pos r F)
      _ = _ := by ring

theorem join_clause (N : ℕ) : HeatOps.Join N := by
  intro Fi Co R _ _ _ pos r Γ p p' d h F G hr
  refine ⟨?_, fun hd hm hF hG s => ?_⟩
  · rw [Lib.Series.kernANorm_eq]
    refine iSup₂_le fun x i => (Lib.Series.anch_mono pos r (fun s => ?_) x i).trans (anch_jAbs_le pos hr Γ h F G x i)
    exact enorm_tsum_le_tsum_enorm
  · have h1 : jAbs Γ h F G s ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ ((Lib.Series.le_anch pos hr (jAbs Γ h F G) s ⟨0, hd⟩).trans
        (anch_jAbs_le pos hr Γ h F G _ _))
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hm hF) hG
    exact (Lib.Series.summable_of_enorm h1).abs

end YMFlow.M2.Proofs.HeatOps
