module

public import SigmaModel.Proofs.Gap.RingEntropyStep.Entropy
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# The entropy of a shielded region from local pieces (towards `GapRingEntropyStep`)

P2:L5970–5974 and L6048–6052. A region `Z` inside a middle region `Mid` which is shielded by
`⋃ Y i`. The sites `Y i` lie in pairwise disjoint free blocks `B i`, and `U i` is a separated
set on which `Y i` is read. The entropy on `Z` is bounded by the direct interactions of the
blocks, the ratio errors on the windows `Y i ∪ U i` and the independence errors of `Y i, U i`.
This replaces the cut factorization `e.gap.cut` of P2:L5853–5858; no corner term appears.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapRingEntropyStep

open Gap

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

theorem interaction_mono (h : Increments v C c) {S S' T T' : v.Sites} (hS : S ⊆ S')
    (hT : T ⊆ T') : interaction C c S T ≤ interaction C c S' T' := by
  unfold interaction
  refine mul_le_mul_of_nonneg_left ?_ h.C_pos.le
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hT
    fun y _ _ => (Real.exp_pos _).le).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun x _ _ =>
    Finset.sum_nonneg fun y _ => (Real.exp_pos _).le

/-- Factorization of the mass over separated free blocks. -/
theorem abs_lm_blocks_le (h : Increments v C c) {ι : Type*} [DecidableEq ι] (B K : ι → v.Sites)
    (z : v.Array) (s : Finset ι)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hK : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B j ⊆ K i) :
    |lm v (Finset.univ \ s.biUnion B) z - lm v Finset.univ z -
        ∑ i ∈ s, (lm v (Finset.univ \ B i) z - lm v Finset.univ z)| ≤
      ∑ i ∈ s, interaction C c (B i) (K i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ih' := ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj))
      (fun i hi j hj => hK i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    set E : v.Sites := Finset.univ \ (insert a t).biUnion B with hE
    have hBt : Disjoint (B a) (t.biUnion B) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        fun hh => ha (hh ▸ hj)
    have hEB : Disjoint E (B a) := by
      rw [Finset.disjoint_left]
      intro x hx hxa
      rw [hE, Finset.mem_sdiff, Finset.biUnion_insert, Finset.mem_union] at hx
      exact hx.2 (Or.inl hxa)
    have h1 := abs_lcd_sub_le h (B := B a) (Y := B a) (U := E) le_rfl hEB z
    have e1 : B a ∪ E = Finset.univ \ t.biUnion B := by
      ext x
      simp only [hE, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.biUnion_insert]
      constructor
      · rintro (hx | hx) hxt
        · exact Finset.disjoint_left.mp hBt hx hxt
        · exact hx (Or.inr hxt)
      · intro hx
        by_cases hxa : x ∈ B a
        · exact Or.inl hxa
        · exact Or.inr fun hh => hh.elim hxa hx
    have e2 : B a ∪ (Finset.univ \ B a) = Finset.univ := by
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h2 : interaction C c (B a) (Finset.univ \ (B a ∪ E)) ≤
        interaction C c (B a) (K a) := by
      refine interaction_mono h le_rfl fun x hx => ?_
      rw [e1, Finset.mem_sdiff] at hx
      have hx' : x ∈ t.biUnion B := by simpa using hx.2
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx'
      exact hK a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun hh => ha (hh ▸ hj)) hxj
    have h3 := h1.trans h2
    unfold lcd at h3
    rw [e1, e2] at h3
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [abs_le] at h3 ih' ⊢
    constructor <;> linarith [h3.1, h3.2, ih'.1, ih'.2]

/-- The factorization of a conditional log density over local pieces; P2:L5853–5858. -/
theorem abs_lcd_pieces_le (h : Increments v C c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B Y U : ι → v.Sites) (hYB : ∀ i, Y i ⊆ B i)
    (hBB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hUB : ∀ i j, Disjoint (U i) (B j))
    (z : v.Array) :
    |lcd (v := v) (Finset.univ.biUnion Y) (Finset.univ \ Finset.univ.biUnion B) z -
        ∑ i, lcd (v := v) (Y i) (U i) z| ≤
      3 * ∑ i, interaction C c (B i) (Finset.univ \ (B i ∪ U i)) := by
  set K : ι → v.Sites := fun i => Finset.univ \ (B i ∪ U i) with hK
  have hKB : ∀ i j : ι, i ≠ j → B j ⊆ K i := by
    intro i j hij x hx
    rw [hK]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    exact ⟨fun hh => Finset.disjoint_left.mp (hBB i j hij) hh hx,
      fun hh => Finset.disjoint_left.mp (hUB i j) hh hx⟩
  have h1 := abs_lm_blocks_le h B K z Finset.univ (fun i _ j _ => hBB i j)
    (fun i _ j _ => hKB i j)
  have h2 := abs_lm_blocks_le h (fun i => B i \ Y i) K z Finset.univ
    (fun i _ j _ hij => (hBB i j hij).mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun i _ j _ hij => Finset.sdiff_subset.trans (hKB i j hij))
  have h2' : ∑ i, interaction C c (B i \ Y i) (K i) ≤ ∑ i, interaction C c (B i) (K i) :=
    Finset.sum_le_sum fun i _ => interaction_mono h Finset.sdiff_subset le_rfl
  have e1 : Finset.univ \ Finset.univ.biUnion (fun i => B i \ Y i) =
      Finset.univ.biUnion Y ∪ (Finset.univ \ Finset.univ.biUnion B) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, not_exists, not_and, not_not]
    constructor
    · intro hx
      by_cases hxB : ∃ i, x ∈ B i
      · obtain ⟨i, hi⟩ := hxB
        exact Or.inl ⟨i, hx i hi⟩
      · exact Or.inr fun i hi => hxB ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | hx) j hj
      · by_cases hij : i = j
        · exact hij ▸ hi
        · exact absurd hj (Finset.disjoint_left.mp (hBB i j hij) (hYB i hi))
      · exact absurd hj (hx j)
  have e2 : ∀ i, Finset.univ \ (B i \ Y i) = Y i ∪ (Finset.univ \ B i) := by
    intro i
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_and, not_not]
    constructor
    · intro hx
      by_cases hxB : x ∈ B i
      · exact Or.inl (hx hxB)
      · exact Or.inr hxB
    · rintro (hx | hx) hxB
      · exact hx
      · exact absurd hxB hx
  rw [e1] at h2
  simp only [e2] at h2
  have h3 : ∀ i, |lcd (v := v) (Y i) (Finset.univ \ B i) z - lcd (v := v) (Y i) (U i) z| ≤
      interaction C c (B i) (K i) := fun i => by
    rw [abs_sub_comm]
    exact abs_lcd_sub_le h (hYB i) (hUB i i) z
  have h4 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i)
  have h5 : ∑ i, (lcd (v := v) (Y i) (Finset.univ \ B i) z - lcd (v := v) (Y i) (U i) z) =
      ∑ i, (lm v (Y i ∪ (Finset.univ \ B i)) z - lm v Finset.univ z) -
        ∑ i, (lm v (Finset.univ \ B i) z - lm v Finset.univ z) -
        ∑ i, lcd (v := v) (Y i) (U i) z := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold lcd; ring
  rw [h5] at h4
  have h6 : lcd (v := v) (Finset.univ.biUnion Y) (Finset.univ \ Finset.univ.biUnion B) z =
      lm v (Finset.univ.biUnion Y ∪ (Finset.univ \ Finset.univ.biUnion B)) z -
        lm v (Finset.univ \ Finset.univ.biUnion B) z := rfl
  rw [h6]
  have h7 : ∑ i, interaction C c (B i) (Finset.univ \ (B i ∪ U i)) =
      ∑ i, interaction C c (B i) (K i) := rfl
  rw [h7]
  rw [abs_le] at h1 h2 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

/-- A region `Z ⊆ Mid` separated by `Y` from the prescriptions `P`; P2:L5970–5973. -/
theorem lr_union_le (h : Increments v C c) {Mid Z Y P : v.Sites} (hZ : Z ⊆ Mid)
    (hY : Disjoint Mid Y) (hP : Disjoint Mid P) (z : v.Array) :
    lr (v := v) (Z ∪ Y) P z ≤
      lr (v := v) Y P z + 2 * interaction C c Mid (Finset.univ \ (Mid ∪ Y)) := by
  have hsub : ∀ U : v.Sites, Disjoint Mid U → U ⊆ Finset.univ \ Mid := by
    intro U hU x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun hh => Finset.disjoint_left.mp hU hh hx
  have h1 := abs_lcd_sub_le h (B := Mid) (Y := Z) (U := Y ∪ P) hZ
    (Finset.disjoint_union_left.mpr ⟨hY.symm, hP.symm⟩) z
  have h2 := abs_lcd_sub_le h (B := Mid) (Y := Z) (U := Y) hZ hY.symm z
  have h3 : interaction C c Mid (Finset.univ \ (Mid ∪ (Y ∪ P))) ≤
      interaction C c Mid (Finset.univ \ (Mid ∪ Y)) :=
    interaction_mono h le_rfl (Finset.sdiff_subset_sdiff le_rfl
      (Finset.union_subset_union_right Finset.subset_union_left))
  have h4 : lr (v := v) (Z ∪ Y) P z - lr (v := v) Y P z =
      lcd (v := v) Z (Y ∪ P) z - lcd (v := v) Z Y z := by
    unfold lr lcd
    rw [Finset.union_assoc, Finset.union_empty, Finset.union_empty]
    ring
  have h1' := (abs_le.mp (h1.trans h3)).2
  have h2' := (abs_le.mp h2).1
  linarith

/-- The entropy of the marginal on a shielded region `Z`. -/
theorem klDiv_shielded_le (h : Increments v C c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B Y U : ι → v.Sites) (hYB : ∀ i, Y i ⊆ B i)
    (hBB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hUB : ∀ i j, Disjoint (U i) (B j))
    {P Mid Z : v.Sites} (hBP : ∀ i, Disjoint (B i) P) (hUP : ∀ i, Disjoint (U i) P)
    (hZ : Z ⊆ Mid) (hMY : Disjoint Mid (Finset.univ.biUnion Y)) (hMP : Disjoint Mid P)
    (q : v.Array) {ε : ℝ} (τ : ι → ℝ) (hτ : ∀ i, 0 ≤ τ i)
    (hεW : ∀ i z, |lr (v := v) (Y i ∪ U i) P z| ≤ ε)
    (hεY : ∀ i z, |lr (v := v) (Y i) P z| ≤ ε)
    (htv : ∀ i, jointTV v.law (Y i) (U i) ≤ ENNReal.ofReal (τ i)) :
    klDiv (marginal (v.given P q) Z) (marginal v.law Z) ≤
      ENNReal.ofReal
        (2 * interaction C c Mid (Finset.univ \ (Mid ∪ Finset.univ.biUnion Y)) +
          ∑ i, (6 * interaction C c (B i) (Finset.univ \ (B i ∪ U i)) +
            C * (Y i).card * (2 * (Real.exp ε - 1) + 2 * τ i))) := by
  have := isProbabilityMeasure_given h P q
  have := isProbabilityMeasure_law h
  set Yt := Finset.univ.biUnion Y with hYt
  set Ut := Finset.univ \ Finset.univ.biUnion B with hUt
  have hYP : Disjoint Yt P := by
    rw [hYt, Finset.disjoint_biUnion_left]
    exact fun i _ => (hBP i).mono_left (hYB i)
  have hZP : Disjoint (Z ∪ Yt) P :=
    Finset.disjoint_union_left.mpr ⟨hMP.mono_left hZ, hYP⟩
  have hPU : P ⊆ Ut := by
    intro x hx
    simp only [hUt, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      not_exists]
    exact fun i hi => Finset.disjoint_left.mp (hBP i) hi hx
  have hYU : Disjoint Yt Ut := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    rw [hYt, Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [hUt, Finset.mem_sdiff, Finset.mem_biUnion] at hxU
    exact hxU.2 ⟨i, Finset.mem_univ _, hYB i hi⟩
  have hUY : ∀ i, Disjoint (U i) Yt := by
    intro i
    rw [hYt, Finset.disjoint_biUnion_right]
    exact fun j _ => (hUB i j).mono_right (hYB j)
  -- data processing from `Z ∪ Yt` to `Z`
  have hdp : klDiv (marginal (v.given P q) Z) (marginal v.law Z) ≤
      klDiv (marginal (v.given P q) (Z ∪ Yt)) (marginal v.law (Z ∪ Yt)) := by
    let pr : (↥(Z ∪ Yt) → X) → (↥Z → X) := fun a x => a ⟨x, Finset.mem_union_left _ x.2⟩
    have hpr : Measurable pr := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hr : Measurable fun (z : v.Array) (x : ↥(Z ∪ Yt)) => z x :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have e : ∀ μ : Measure v.Array, marginal μ Z = (marginal μ (Z ∪ Yt)).map pr := by
      intro μ
      unfold marginal
      rw [Measure.map_map hpr hr]
      rfl
    have hfin : ∀ μ : Measure v.Array, IsFiniteMeasure μ →
        IsFiniteMeasure (marginal μ (Z ∪ Yt)) := fun μ _ => by
      unfold marginal; infer_instance
    have := hfin (v.given P q) inferInstance
    have := hfin v.law inferInstance
    rw [e, e]
    exact klDiv_map_le _ _ hpr
  refine hdp.trans ?_
  rw [klDiv_marginal h hZP q]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the shielded region is removed
  have hint : ∀ S : v.Sites, Disjoint S P → Integrable (lr (v := v) S P) (v.given P q) :=
    fun S hS => integrable_of_abs_le (measurable_lr h _ _) (abs_lr_le h hS)
  have h1 : (∫ z, lr (Z ∪ Yt) P z ∂v.given P q) ≤
      (∫ z, lr Yt P z ∂v.given P q) +
        2 * interaction C c Mid (Finset.univ \ (Mid ∪ Yt)) := by
    refine (integral_mono (hint _ hZP) ((hint _ hYP).add (integrable_const
      (2 * interaction C c Mid (Finset.univ \ (Mid ∪ Yt)))))
      fun z => lr_union_le h hZ hMY hMP z).trans_eq ?_
    rw [integral_add' (hint _ hYP) (integrable_const _), integral_const, probReal_univ,
      one_smul]
  refine h1.trans ?_
  rw [add_comm (2 * interaction C c Mid (Finset.univ \ (Mid ∪ Yt)))]
  refine add_le_add ?_ le_rfl
  -- the Jensen step and the factorization
  have h2 := integral_lr_le h hPU hYU q
  set E := 3 * ∑ i, interaction C c (B i) (Finset.univ \ (B i ∪ U i)) with hE
  have h3 : ∀ z, |lcd (v := v) Yt Ut z - ∑ i, lcd (v := v) (Y i) (U i) z| ≤ E :=
    abs_lcd_pieces_le h B Y U hYB hBB hUB
  have hbg : ∀ i z, |lcd (v := v) (Y i) (U i) z| ≤ C * (Y i).card := fun i =>
    abs_lcd_le h ((hUB i i).symm.mono_left (hYB i))
  have hig : ∀ i, Integrable (lcd (v := v) (Y i) (U i)) (v.given P q) := fun i =>
    integrable_of_abs_le (measurable_lcd h _ _) (hbg i)
  set F : ι → v.Array → ℝ := fun i z => ∫ u, lcd (v := v) (Y i) (U i) (probPatch (Y i) z u) ∂v.law
    with hF
  have hiF : ∀ i, Integrable (F i) (v.given P q) := fun i =>
    integrable_of_abs_le (measurable_resampled h _ (measurable_lcd h _ _))
      (abs_resampled_le h _ (hbg i))
  have hih : Integrable (lcd (v := v) Yt Ut) (v.given P q) :=
    integrable_of_abs_le (measurable_lcd h _ _) (abs_lcd_le h hYU)
  set G : v.Array → ℝ := fun z => ∫ u, lcd (v := v) Yt Ut (probPatch Yt z u) ∂v.law with hG
  have hiG : Integrable G (v.given P q) :=
    integrable_of_abs_le (measurable_resampled h _ (measurable_lcd h _ _))
      (abs_resampled_le h _ (abs_lcd_le h hYU))
  have hsg : Integrable (fun z => ∑ i, lcd (v := v) (Y i) (U i) z) (v.given P q) :=
    integrable_finsetSum Finset.univ fun i _ => hig i
  have hsF : Integrable (fun z => ∑ i, F i z) (v.given P q) :=
    integrable_finsetSum Finset.univ fun i _ => hiF i
  have h4 : (∫ z, lcd (v := v) Yt Ut z ∂v.given P q) ≤
      (∑ i, ∫ z, lcd (v := v) (Y i) (U i) z ∂v.given P q) + E := by
    have hle : ∀ z, lcd (v := v) Yt Ut z ≤ (∑ i, lcd (v := v) (Y i) (U i) z) + E := fun z => by
      have := (abs_le.mp (h3 z)).2
      linarith
    have hadd : Integrable (fun z => (∑ i, lcd (v := v) (Y i) (U i) z) + E) (v.given P q) :=
      hsg.add (integrable_const E)
    refine (integral_mono hih hadd hle).trans_eq ?_
    rw [integral_add hsg (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun i _ => hig i]
  have h5 : ∀ z, (∑ i, F i z) - E ≤ G z := by
    intro z
    have hm := Prescribed.measurable_patch_right (X := fun _ : Site v.w v.w => X) Yt z
    have heq : ∀ i u, lcd (v := v) (Y i) (U i) (probPatch Yt z u) =
        lcd (v := v) (Y i) (U i) (probPatch (Y i) z u) := by
      intro i u
      refine lcd_congr fun x hx => ?_
      by_cases hxY : x ∈ Y i
      · have : x ∈ Yt := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxY⟩
        simp [probPatch, hxY, this]
      · have hxU : x ∈ U i := (Finset.mem_union.mp hx).resolve_left hxY
        have : x ∉ Yt := Finset.disjoint_left.mp (hUY i) hxU
        simp [probPatch, hxY, this]
    have hig' : ∀ i, Integrable
        (fun u => lcd (v := v) (Y i) (U i) (probPatch Yt z u)) v.law := fun i =>
      integrable_of_abs_le (M := C * (Y i).card) ((measurable_lcd h _ _).comp hm)
        fun u => hbg i _
    have hih' : Integrable (fun u => lcd (v := v) Yt Ut (probPatch Yt z u)) v.law :=
      integrable_of_abs_le (M := C * Yt.card) ((measurable_lcd h _ _).comp hm)
        fun u => abs_lcd_le h hYU _
    have hsg' : Integrable
        (fun u => ∑ i, lcd (v := v) (Y i) (U i) (probPatch Yt z u)) v.law :=
      integrable_finsetSum Finset.univ fun i _ => hig' i
    have hsum : (∫ u, (∑ i, lcd (v := v) (Y i) (U i) (probPatch Yt z u)) - E ∂v.law) =
        (∑ i, F i z) - E := by
      rw [integral_sub hsg' (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun i _ => hig' i]
      simp only [hF, heq]
    have hle : ∀ u, (∑ i, lcd (v := v) (Y i) (U i) (probPatch Yt z u)) - E ≤
        lcd (v := v) Yt Ut (probPatch Yt z u) := fun u => by
      have := (abs_le.mp (h3 (probPatch Yt z u))).1
      linarith
    have hsub : Integrable
        (fun u => (∑ i, lcd (v := v) (Y i) (U i) (probPatch Yt z u)) - E) v.law :=
      hsg'.sub (integrable_const E)
    rw [← hsum]
    exact integral_mono hsub hih' hle
  have h6 : (∑ i, ∫ z, F i z ∂v.given P q) - E ≤ ∫ z, G z ∂v.given P q := by
    have hsub : Integrable (fun z => (∑ i, F i z) - E) (v.given P q) :=
      hsF.sub (integrable_const E)
    refine le_of_eq_of_le ?_ (integral_mono hsub hiG h5)
    rw [integral_sub hsF (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun i _ => hiF i]
  have h7 : ∀ i, (∫ z, lcd (v := v) (Y i) (U i) z ∂v.given P q) - (∫ z, F i z ∂v.given P q) ≤
      C * (Y i).card * (2 * (Real.exp ε - 1) + 2 * τ i) := fun i =>
    local_term_le h ((hUB i i).symm.mono_left (hYB i))
      (Finset.disjoint_union_left.mpr ⟨(hBP i).mono_left (hYB i), hUP i⟩) q (hτ i) (hεW i)
      (hεY i) (htv i)
  have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h7 i
  rw [Finset.sum_sub_distrib] at h8
  have h9 : ∑ i, (6 * interaction C c (B i) (Finset.univ \ (B i ∪ U i)) +
      C * (Y i).card * (2 * (Real.exp ε - 1) + 2 * τ i)) =
      2 * E + ∑ i, C * (Y i).card * (2 * (Real.exp ε - 1) + 2 * τ i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hE]
    ring
  rw [h9]
  change (∫ z, lr Yt P z ∂v.given P q) ≤ _
  change _ ≤ (∫ z, lcd (v := v) Yt Ut z ∂v.given P q) - ∫ z, G z ∂v.given P q at h2
  linarith

end SigmaModel.GapRingEntropyStep
