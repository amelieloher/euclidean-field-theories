module

public import SigmaModel.Statements.Gap.StripParts
import SigmaModel.Proofs.Gap.CutJensen.Proof
import SigmaModel.Proofs.Gap.StripDensity.Proof
import SigmaModel.Proofs.Gap.GoodRing.Disintegrate
import SigmaModel.Proofs.Gap.StripEntropy.Geometry

/-!
# The entropy at one depth and one offset, for `GapStripEntropy` (P2:L5872–5891)

The strips of a system are cut into pieces of length `l = K²`, shifted by an offset `a`.
`GapStripDensity` and `GapCutJensen` bound the entropy between the two prescribed laws on the
strips by a corner and interaction term, by the variation of the reference law from a product on
each piece, and by a weight of each piece which measures the distances of the two prescribed laws
from the reference law near it.
-/

public section

namespace SigmaModel.GapStripEntropy

open Gap GapStripDensity MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

/-- Variation of the law with `P` prescribed from the reference law on the sites `N`. -/
@[expose] noncomputable def dev (v : VertexLaw X) (P : v.Sites) (q : v.Array) (N : v.Sites) :
    ℝ :=
  (Bg.tv (marginal (v.given P q) N) (marginal v.law N)).toReal

/-- The part of the bound which depends on the prescribed laws, for one piece. -/
@[expose] noncomputable def weight (v : VertexLaw X) (C : ℝ) (P P' : v.Sites) (q q' : v.Array)
    (R : Rectangle v.w) (axis : Bool) (l a p K : ℕ) : ℝ :=
  2 * C * ((R.piece axis l a p).sites.card : ℝ) *
    (2 * dev v P q ((R.piece axis l a p).sites ∪ (R.piece axis l a p).outerStrips axis K) +
      dev v P' q' ((R.piece axis l a p).sites ∪ (R.piece axis l a p).outerStrips axis K))

theorem dev_nonneg (P : v.Sites) (q : v.Array) (N : v.Sites) : 0 ≤ dev v P q N :=
  ENNReal.toReal_nonneg

private theorem tv_marginal_le_one (hinc : v.increments C c) (P : v.Sites) (q : v.Array)
    (N : v.Sites) : Bg.tv (marginal (v.given P q) N) (marginal v.law N) ≤ 1 := by
  have := GapGoodRing.isProbabilityMeasure_given hinc P q
  have : IsProbabilityMeasure v.law :=
    GapAnnulus.Bounded.isProbability_law (v := v) ⟨C, hinc.1⟩
  have : IsProbabilityMeasure (marginal (v.given P q) N) :=
    (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict N).aemeasurable).2 ‹_›
  have : IsProbabilityMeasure (marginal v.law N) :=
    (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict N).aemeasurable).2 ‹_›
  exact Bg.TotalVariation.le_iff_event.mpr fun _ _ =>
    ⟨prob_le_one.trans (by simp), prob_le_one.trans (by simp)⟩

theorem dev_le_one (hinc : v.increments C c) (P : v.Sites) (q : v.Array) (N : v.Sites) :
    dev v P q N ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using tv_marginal_le_one hinc P q N)

theorem dev_mono (hinc : v.increments C c) (P : v.Sites) (q : v.Array) {S T : v.Sites}
    (h : S ⊆ T) : dev v P q S ≤ dev v P q T := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (tv_marginal_le_one hinc P q T)) ?_
  let f : (T → X) → (S → X) := fun z i => z ⟨i, h i.property⟩
  have hf : Measurable f := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hm (μ : Measure v.Array) : (marginal μ T).map f = marginal μ S :=
    Measure.map_map hf (Finset.measurable_restrict T)
  rw [← hm, ← hm v.law]
  exact Bg.TotalVariation.map _ _ hf

/-- `GapCutJensen` for pieces with an arbitrary finite set of indices, P2:L5872–5876. -/
private theorem entropy_le [StandardBorelSpace X] (hC : 0 < C) (hc : 0 < c)
    (hinc : v.increments C c) {ι : Type*} [Fintype ι] (Y U₀ : ι → v.Sites) (V U A : v.Sites)
    (hA : A = V ∪ Finset.univ.biUnion Y) (hAU : Disjoint A U) (hU₀ : ∀ i, U₀ i ⊆ U)
    (hVY : Disjoint V (Finset.univ.biUnion Y)) (hY : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    {err : ℝ} (hlog : ∀ z : v.Array, |Real.log (v.conditionalDensity A U z /
      (v.density V z * ∏ i, v.conditionalDensity (Y i) (U₀ i) z))| ≤ err)
    (P P' : v.Sites) (hP : P ⊆ U) (hP' : P' ⊆ U) (q q' : v.Array) :
    entropy (marginal (v.given P q) A) (marginal (v.given P' q') A) ≤
      ENNReal.ofReal (2 * err + ∑ i, 2 * C * (Y i).card *
        (2 * dev v P q (Y i ∪ U₀ i) + dev v P' q' (Y i ∪ U₀ i) +
          (jointTV v.law (Y i) (U₀ i)).toReal)) := by
  let e := (Fintype.equivFin ι).symm
  have hunion : (Finset.univ.biUnion fun i => Y (e i)) = Finset.univ.biUnion Y := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact e.exists_congr_left.trans (by simp)
  have h := GapCutJensen.proof X v C c hC hc hinc (Fintype.card ι) (fun i => Y (e i))
    (fun i => U₀ (e i)) V U
  have h' := h (by rwa [hunion, ← hA]) (fun i => ⟨hU₀ _, hVY.mono_right
    (Finset.subset_biUnion_of_mem Y (Finset.mem_univ _))⟩)
    (fun i j hij => hY _ _ (e.injective.ne hij)) err
    (fun z => by
      rw [hunion, ← hA, Equiv.prod_comp e (fun i => v.conditionalDensity (Y i) (U₀ i) z)]
      exact hlog z) P P' hP hP' q q'
  rw [hunion, ← hA] at h'
  refine h'.trans_eq (congrArg (fun s => ENNReal.ofReal (2 * err + s)) ?_)
  exact Equiv.sum_comp e (fun i => 2 * C * (Y i).card *
    (2 * dev v P q (Y i ∪ U₀ i) + dev v P' q' (Y i ∪ U₀ i) +
      (jointTV v.law (Y i) (U₀ i)).toReal))

/-- The variation from a product on one piece, P2:L5885–5888. -/
private theorem jointTV_le (hC : 0 < C) (hpar : v.parallel C c) (R : Rectangle v.w)
    (axis : Bool) (l a p K b : ℕ) (hb : R.axisLength axis = b) (hb1 : 1 ≤ b) (hK : 1 ≤ K)
    (hw : b + 4 * K ≤ v.w) (hlen : R.axisLength (!axis) ≤ v.w) (hL : l + b + 4 * K ≤ v.w) :
    (jointTV v.law (R.piece axis l a p).sites
        ((R.piece axis l a p).outerStrips axis K)).toReal ≤
      C * (2 + ((l + b + 4 * K : ℕ) : ℝ)) ^ 2 * Real.exp (-c * K) := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  exact hpar _ _ (piece_disjoint_outer R axis l a p K b hb hw hlen) _ _ K (by omega) hL hK
    (piece_subset_square R axis l a p K b hb) (piece_bands R axis l a p K b hb hb1 hK hw)

/-- The strips of a system are not longer than the period. -/
theorem length_le_period {w K b M : ℕ} {O V : Finset (Site w w)} {R : Fin M → Rectangle w}
    {axis : Fin M → Bool} (h : StripSystem O K b R axis V) (σ : Fin M) :
    (R σ).axisLength (!axis σ) ≤ w := by
  have hv := (h.valid σ).1.2.2
  unfold Rectangle.axisLength
  unfold Rectangle.longest at hv
  split <;> omega

/-- The entropy at one depth and one offset, with the constants of `GapStripDensity`. -/
theorem exists_depth_bound (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
      ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X),
      3 ≤ v.w → v.increments C c → v.parallel C c →
      ∀ (K b M Λ t : ℕ) (R : Fin M → Rectangle v.w) (axis : Fin M → Bool) (V P P' : v.Sites),
      1 ≤ b → b ≤ K → M ≤ 8 → StripSystem (P ∪ P') K b R axis V →
      (boundary V).card ≤ Λ * K → (∀ σ, (R σ).axisLength (!axis σ) ≤ Λ * t) →
      K ^ 2 + b + 4 * K ≤ v.w → ∀ a < K ^ 2, ∀ q q' : v.Array,
      entropy (marginal (v.given P q) (stripSites R V))
          (marginal (v.given P' q') (stripSites R V)) ≤
        ENNReal.ofReal
          (2 * (C' * (Λ * K + 8 * Λ * t / K + 16 * K + Real.exp (-c' * K) * (8 * Λ * t))) +
            16 * b * Λ * C *
              (C * (2 + ((K ^ 2 + b + 4 * K : ℕ) : ℝ)) ^ 2 * Real.exp (-c * K)) * t +
            ∑ σ, ∑ p ∈ Finset.range (Λ * t / K ^ 2 + 2),
              weight v C P P' q q' (R σ) (axis σ) (K ^ 2) a p K) := by
  obtain ⟨C', c', hC', hc', hden⟩ := GapStripDensity.proof C c hC hc
  refine ⟨C', c', hC', hc', ?_⟩
  intro X _ _ v h3 hinc hpar K b M Λ t R axis V P P' hb hbK hM S hcorner hlength hcu a ha q q'
  have hK : 1 ≤ K := hb.trans hbK
  have hl0 : 0 < K ^ 2 := by positivity
  set m : ℕ := Λ * t / K ^ 2 + 2 with hm
  set J : ℝ := C * (2 + ((K ^ 2 + b + 4 * K : ℕ) : ℝ)) ^ 2 * Real.exp (-c * K) with hJ
  set err : ℝ := C' * (Λ * K + 8 * Λ * t / K + 16 * K + Real.exp (-c' * K) * (8 * Λ * t))
    with herr
  set Y := fun (σ : Fin M) (p : ℕ) => ((R σ).piece (axis σ) (K ^ 2) a p).sites with hY
  set U₀ := fun (σ : Fin M) (p : ℕ) =>
    ((R σ).piece (axis σ) (K ^ 2) a p).outerStrips (axis σ) K with hU₀
  have hsys : StripSystem ∅ K b R axis V :=
    ⟨S.valid, S.corner, S.apart, Finset.disjoint_empty_left _⟩
  have hcover : ∀ σ, (R σ).axisLength (!axis σ) + a ≤ m * K ^ 2 := by
    intro σ
    have h₁ := hlength σ
    have h₂ := Nat.lt_div_mul_add (a := Λ * t) hl0
    rw [hm, add_mul]
    omega
  obtain ⟨⟨hVY, hstrip, hstripU, hsub, hYY⟩, hlog⟩ :=
    hden X v h3 hinc K b M R axis V hb hbK hsys (K ^ 2) a m ha hcover
  have hfree := S.free
  have hP : P ⊆ Finset.univ \ (V ∪ Finset.univ.biUnion fun σ =>
      ((R σ).normalBox (axis σ) K).sites) := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp hfree (Finset.mem_union_left _ hx)⟩
  have hP' : P' ⊆ Finset.univ \ (V ∪ Finset.univ.biUnion fun σ =>
      ((R σ).normalBox (axis σ) K).sites) := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp hfree (Finset.mem_union_right _ hx)⟩
  refine (entropy_le hC hc hinc _ _ V _ (stripSites R V) hstrip hstripU hsub hVY hYY hlog
    P P' hP hP' q q').trans (ENNReal.ofReal_le_ofReal ?_)
  have hsumlen : ∑ σ, ((R σ).axisLength (!axis σ) : ℝ) ≤ 8 * Λ * t := by
    have h₁ : ∑ σ, (R σ).axisLength (!axis σ) ≤ 8 * (Λ * t) :=
      (Finset.sum_le_card_nsmul _ _ _ fun σ _ => hlength σ).trans (by
        rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hM)
    rw [mul_assoc]
    exact_mod_cast h₁
  -- the corner and interaction term
  have herr' : C' * ((boundary V).card + K * (M * m) +
      Real.exp (-c' * K) * ∑ σ, ((R σ).axisLength (!axis σ) : ℝ)) ≤ err := by
    refine mul_le_mul_of_nonneg_left ?_ hC'.le
    have h₁ : ((boundary V).card : ℝ) ≤ Λ * K := by exact_mod_cast hcorner
    have h₂ : (m : ℝ) ≤ Λ * t / K ^ 2 + 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := Λ * t) (n := K ^ 2)
      rw [hm, Nat.cast_add, Nat.cast_ofNat]
      refine add_le_add (this.trans_eq ?_) le_rfl
      push_cast
      rfl
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have h₃ : (K : ℝ) * (M * m) ≤ 8 * Λ * t / K + 16 * K := by
      have hM' : (M : ℝ) ≤ 8 := by exact_mod_cast hM
      calc (K : ℝ) * (M * m) ≤ K * (8 * (Λ * t / K ^ 2 + 2)) := by gcongr
        _ = 8 * Λ * t / K + 16 * K := by
            field_simp
            ring
    have h₄ := mul_le_mul_of_nonneg_left hsumlen (Real.exp_pos (-c' * K)).le
    linarith
  -- the variations from a product
  have hjoint : ∀ σ : Fin M, ∀ p : Fin m, (jointTV v.law (Y σ p) (U₀ σ p)).toReal ≤ J := by
    intro σ p
    have hv := S.valid σ
    exact jointTV_le hC hpar (R σ) (axis σ) (K ^ 2) a p K b hv.2.1 hb hK hv.2.2
      (length_le_period S σ) hcu
  have hcount : ∑ σ, ∑ p : Fin m, ((Y σ p).card : ℝ) ≤ b * (8 * Λ * t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsumlen (Nat.cast_nonneg b))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h₁ : ∑ p : Fin m, (Y σ p).card ≤ b * (R σ).axisLength (!axis σ) := by
      refine (Finset.sum_le_sum fun (p : Fin m) _ =>
        card_piece_le (R σ) (axis σ) (K ^ 2) a p b (S.valid σ).2.1).trans ?_
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left b (sum_card_pieceRange_le _ _ _ _)
    exact_mod_cast h₁
  have hsplit : ∑ x : Fin M × Fin m, 2 * C * ((Y x.1 x.2).card : ℝ) *
        (2 * dev v P q (Y x.1 x.2 ∪ U₀ x.1 x.2) + dev v P' q' (Y x.1 x.2 ∪ U₀ x.1 x.2) +
          (jointTV v.law (Y x.1 x.2) (U₀ x.1 x.2)).toReal) ≤
      (∑ σ, ∑ p ∈ Finset.range m,
        weight v C P P' q q' (R σ) (axis σ) (K ^ 2) a p K) + 16 * b * Λ * C * J * t := by
    rw [Fintype.sum_prod_type]
    have h₁ : ∀ σ : Fin M, ∀ p : Fin m, 2 * C * ((Y σ p).card : ℝ) *
        (2 * dev v P q (Y σ p ∪ U₀ σ p) + dev v P' q' (Y σ p ∪ U₀ σ p) +
          (jointTV v.law (Y σ p) (U₀ σ p)).toReal) ≤
        weight v C P P' q q' (R σ) (axis σ) (K ^ 2) a p K + 2 * C * J * ((Y σ p).card : ℝ) := by
      intro σ p
      have := mul_le_mul_of_nonneg_left (hjoint σ p)
        (show 0 ≤ 2 * C * ((Y σ p).card : ℝ) by positivity)
      simp only [weight, hY, hU₀] at this ⊢
      linarith
    refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun p _ => h₁ σ p).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (le_of_eq ?_) ?_
    · exact Finset.sum_congr rfl fun σ _ => Fin.sum_univ_eq_sum_range
        (fun p => weight v C P P' q q' (R σ) (axis σ) (K ^ 2) a p K) m
    · have := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 2 * C * J by positivity)
      linarith
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left herr' (zero_le_two (α := ℝ))) hsplit
  refine h₂.trans_eq ?_
  ring

end SigmaModel.GapStripEntropy
