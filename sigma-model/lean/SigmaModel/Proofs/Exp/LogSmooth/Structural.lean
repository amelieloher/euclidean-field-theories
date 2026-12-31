module

public import SigmaModel.Statements.Exp.Log
public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet
public import SigmaModel.Proofs.Obs.Loads.JoinedSupport
public import SigmaModel.Proofs.Bg.Polymer.Mayer.Local
public import SigmaModel.Proofs.Bg.Polymer.Gas.ConnectedSelections

/-! Support, locality and rescaling for LogSmoothBounds (L1680–L1685, L1729–L1741). -/

public section

namespace SigmaModel.LogSmooth

open Bg.Polymer
open scoped Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
  {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}

omit [AddCommGroup G] in
theorem rotation_zero {m : ℕ} (A : Fin m → G → Skew n) (q : Config G n) :
    rotateSpins A 0 q = q := by
  funext x
  apply Subtype.ext
  rw [ObsJets.rotateSpins_ambient]
  have hz : (∑ j : Fin m, (0 : ℝ) • ObsJets.matrixEnd n (A j x)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact zero_smul ℝ (ObsJets.matrixEnd n (A j x))
  change NormedSpace.exp (∑ j : Fin m, (0 : ℝ) • ObsJets.matrixEnd n (A j x)) _ = _
  rw [hz, NormedSpace.exp_zero]
  rfl

theorem jet_smul {r : ℕ} {o : G} {E : Finset (EdgeOf G)} {f : Config G n → 𝕜}
    {N k : ℝ} (hk : 0 ≤ k) (h : T.JetLe r u o E f N)
    (hs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) :
    T.JetLe r u o E (fun q => k • f q) (k * N) := by
  obtain ⟨a, ha, hb⟩ := h
  refine ⟨fun j => k * a j, ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha hk
  · intro j hj q hq A hA
    rw [iteratedFDeriv_const_smul_apply' ((hs q hq j A).of_le (by exact_mod_cast hj)),
      smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (hb j hj q hq A hA) hk

theorem jet_value {r : ℕ} {o : G} {E : Finset (EdgeOf G)} {f : Config G n → 𝕜}
    {N : ℝ} (h : T.JetLe r u o E f N) (hu : 0 < u) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) : ‖f q‖ ≤ N := by
  obtain ⟨a, ha, hb⟩ := h
  have ha0 (j : ℕ) (hj : j ≤ r) : 0 ≤ a j :=
    (norm_nonneg _).trans (hb j hj q hq (fun _ _ => 0) (by
      intro i x v
      simp
      positivity))
  have h0 := hb 0 (Nat.zero_le r) q hq (fun _ _ => 0) (by intro i; exact Fin.elim0 i)
  have hv : ‖f q‖ ≤ a 0 := by
    have he : (![] : Fin 0 → ℝ) = 0 := Subsingleton.elim _ _
    rw [iteratedFDeriv_zero_apply] at h0
    change ‖f (rotateSpins (fun _ _ => 0) ![] q)‖ ≤ a 0 at h0
    rw [he, rotation_zero] at h0
    exact h0
  exact hv.trans ((Finset.single_le_sum (f := a)
    (fun j hj => ha0 j (by simpa using hj)) (Finset.mem_range.mpr (Nat.zero_lt_succ r))).trans ha)

@[expose] noncomputable def scaled (S : Selections 𝕜 n G Λ) (t : Λ → ℝ) : Selections 𝕜 n G Λ :=
  { S with weight := fun C q => (∏ l ∈ C, t l) • S.weight C q }

omit [AddCommGroup G] in
theorem scaled_supp (t : Λ → ℝ) : (scaled S t).supp = S.supp := rfl

omit [AddCommGroup G] in
theorem scaled_tupleSupp (t : Λ → ℝ) (c : Tuple (Finset Λ)) :
    (scaled S t).tupleSupp c = S.tupleSupp c := rfl

theorem scaled_local (h : S.IsLocal T u) (t : Λ → ℝ) : (scaled S t).IsLocal T u := by
  refine ⟨h.supp_nonempty, h.sites, h.outs_sub, h.anchor_mem, h.anchor_nonneg, h.anchor_sum,
    h.valid_iff, ?_, ?_, ?_, ?_⟩
  · intro V D hd ht
    change (∏ l ∈ D, t l) • S.weight D V =
      ∏ C ∈ components S.supp D, (∏ l ∈ C, t l) • S.weight C V
    simp only [RCLike.real_smul_eq_coe_mul, Finset.prod_mul_distrib]
    rw [h.weight_prod V D hd ht]
    congr 1
    push_cast
    exact Gas.prod_components (supp := S.supp) (D := D) (fun l => (t l : 𝕜))
  · intro C hC v v' hv
    exact congrArg (fun a => (∏ l ∈ C, t l) • a) (h.isLocal C hC hv)
  · intro C
    exact (h.measurable C).const_smul _
  · intro C g V
    exact congrArg (fun a => (∏ l ∈ C, t l) • a) (h.invariant C g V)

theorem scaled_bounds {r M : ℕ} {Q X : ℝ} {m : ℕ} {a t : Λ → ℝ}
    (h : S.HasBounds T u r M Q X m a) (ht : ∀ l, 1 ≤ t l) :
    (scaled S t).HasBounds T u r M Q X m (fun l => t l * a l) := by
  have ht0 (C : Finset Λ) : 0 ≤ ∏ l ∈ C, t l :=
    Finset.prod_nonneg fun l _ => (zero_le_one.trans (ht l))
  refine ⟨fun l => mul_nonneg (zero_le_one.trans (ht l)) (h.nonneg l), ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact h.conn l (fun ha => hl (by simp [ha]))
  · intro C hC V hV k A
    exact (h.smooth C hC V hV k A).const_smul _
  · intro C hC o ho
    have hh := jet_smul (ht0 C) (h.jet C hC o ho) (h.smooth C hC)
    change T.JetLe r u o (S.graph T C) (fun q => (∏ l ∈ C, t l) • S.weight C q) _
    convert hh using 1
    change Q * (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m *
      (∏ l ∈ C, t l * a l) = (∏ l ∈ C, t l) *
        (Q * (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l)
    rw [Finset.prod_mul_distrib]
    ring
  · intro C hC V hV
    change ‖(∏ l ∈ C, t l) • S.weight C V‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht0 C)]
    refine (mul_le_mul_of_nonneg_left (h.value C hC V hV) (ht0 C)).trans_eq ?_
    change (∏ l ∈ C, t l) *
      (Q * (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l) =
      Q * (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, t l * a l
    rw [Finset.prod_mul_distrib]
    ring

theorem scaled_summand (t : Λ → ℝ) (sel : Tuple (Finset Λ) → Prop) (o : G)
    (P : Finset G) (E : Finset (EdgeOf G)) (c : Tuple (Finset Λ)) (q : Config G n) :
    (scaled S t).smoothSummand T sel o P E c q =
      (∏ i, ∏ l ∈ c.2 i, t l) • S.smoothSummand T sel o P E c q := by
  unfold Selections.smoothSummand
  split
  next h =>
    have h' : (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧
        S.tupleGraphOf T c = E := h
    rw [ite_eq_left h']
    unfold Selections.tupleWeight
    change (S.tupleAnchor c o : 𝕜) * (((factorialWeight c *
      ursell (tupleGraph S.support c) : ℝ) : 𝕜) *
      (∏ i, (∏ l ∈ c.2 i, t l) • S.weight (c.2 i) q)) = _
    simp only [RCLike.real_smul_eq_coe_mul, Finset.prod_mul_distrib]
    push_cast
    ring
  next h =>
    have h' : ¬ ((∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧
        S.tupleGraphOf T c = E) := h
    simp [h']

theorem sites_tuple (h : S.IsLocal T u) (c : Tuple (Finset Λ)) :
    T.sites (S.tupleGraphOf T c) = S.tupleSupp c := by
  ext x
  simp only [Periods.sites, Selections.tupleGraphOf, Selections.graph, Finset.mem_union,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, Selections.tupleSupp,
    tupleSupport, Selections.support, supportUnion]
  constructor
  · rintro (⟨e, ⟨i, l, hl, he⟩, rfl⟩ | ⟨e, ⟨i, l, hl, he⟩, rfl⟩)
    · refine ⟨i, l, hl, ?_⟩
      rw [← h.sites l]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)
    · refine ⟨i, l, hl, ?_⟩
      rw [← h.sites l]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip he)
  · rintro ⟨i, l, hl, hx⟩
    rw [← h.sites l] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact Or.inl ⟨e, ⟨i, l, hl, he⟩, rfl⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact Or.inr ⟨e, ⟨i, l, hl, he⟩, rfl⟩

omit [AddCommGroup G] in
theorem support_subset_tuple (c : Tuple (Finset Λ)) (i : Fin (c.1 + 1)) :
    S.support (c.2 i) ⊆ S.tupleSupp c := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

theorem graph_subset_tuple (c : Tuple (Finset Λ)) (i : Fin (c.1 + 1)) :
    S.graph T (c.2 i) ⊆ S.tupleGraphOf T c := by
  intro e he
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩

theorem summand_smooth {r M : ℕ} {Q X : ℝ} {m : ℕ} {a : Λ → ℝ}
    (h : S.HasBounds T u r M Q X m a)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (k : ℕ) (A : Fin k → G → Skew n) :
    ContDiffAt ℝ r (fun z => S.smoothSummand T sel o P E c (rotateSpins A z q)) 0 := by
  unfold Selections.smoothSummand
  split
  next hc =>
    have H (i : Fin (c.1 + 1)) := h.smooth (c.2 i) (hc.1 i) q
      (fun e he => hq e (hc.2.2.2 ▸ graph_subset_tuple c i he)) k A
    unfold Selections.tupleWeight
    exact contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_prod fun i _ => H i))
  next => exact contDiffAt_const

theorem summand_local (h : S.IsLocal T u) (sel : Tuple (Finset Λ) → Prop) (o : G)
    (P : Finset G) (E : Finset (EdgeOf G)) (c : Tuple (Finset Λ)) :
    DependsOn (S.smoothSummand T sel o P E c) (T.sites E : Set G) := by
  intro q q' hq
  unfold Selections.smoothSummand
  split
  next hc =>
    unfold Selections.tupleWeight
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    apply h.isLocal (c.2 i) (hc.1 i).2.1
    intro x hx
    apply hq
    change x ∈ T.sites E
    rw [← hc.2.2.2, sites_tuple h]
    exact support_subset_tuple c i hx
  next => rfl

theorem summand_invariant (h : S.IsLocal T u) (sel : Tuple (Finset Λ) → Prop) (o : G)
    (P : Finset G) (E : Finset (EdgeOf G)) (c : Tuple (Finset Λ))
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config G n) :
    S.smoothSummand T sel o P E c (rotConfig g q) = S.smoothSummand T sel o P E c q := by
  unfold Selections.smoothSummand Selections.tupleWeight
  simp only [h.invariant]

private theorem connected_union {I : Type*} (H : SimpleGraph I) (p : I → Finset G)
    (P : Finset G) (hP : ∀ x, x ∈ P ↔ ∃ i, x ∈ p i)
    (hc : ∀ i, T.Connected (p i)) (hH : H.Connected)
    (ha : ∀ i j, H.Adj i j → ∃ x, x ∈ p i ∧ x ∈ p j) :
    T.Connected P := by
  intro x hx y hy
  obtain ⟨i, hi⟩ := (hP x).mp hx
  obtain ⟨j, hj⟩ := (hP y).mp hy
  have step (k : I) (v w : G) (hv : v ∈ p k) (hw : w ∈ p k) :
      Relation.ReflTransGen (fun a b => b ∈ P ∧ T.Adj a b) v w :=
    Relation.ReflTransGen.mono
      (r := fun a b => b ∈ p k ∧ T.Adj a b)
      (fun _ b h => ⟨(hP b).mpr ⟨k, h.1⟩, h.2⟩) _ _ (hc k v hv w hw)
  have h := (SimpleGraph.reachable_iff_reflTransGen i j).mp (hH.preconnected i j)
  have reach : ∀ j, Relation.ReflTransGen H.Adj i j →
      ∀ y ∈ p j, Relation.ReflTransGen (fun a b => b ∈ P ∧ T.Adj a b) x y := by
    intro j hj
    induction hj with
    | refl => exact fun y hy => step i x y hi hy
    | @tail k l _ hkl ih =>
      intro y hy
      obtain ⟨w, hw, hw'⟩ := ha k l hkl
      exact (ih w hw).trans (step l w y hw' hy)
  exact reach j h y hj

private theorem connected_of_overlap {I : Type*} (p : I → Finset G) (P : Finset G)
    (hP : ∀ x, x ∈ P ↔ ∃ i, x ∈ p i)
    (hc : ∀ i, T.Connected (p i)) (hH : (overlapGraph p).Connected) :
    T.Connected P := by
  apply connected_union (overlapGraph p) p P hP hc hH
  intro i j hij
  rw [overlapGraph, SimpleGraph.fromRel_adj] at hij
  rcases hij.2 with h | h
  · exact Finset.not_disjoint_iff.mp h
  · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨x, hx', hx⟩

private theorem connected_selection (C : Finset Λ) (hc : connected S.supp C)
    (h : ∀ l ∈ C, T.Connected (S.supp l)) :
    T.Connected (S.support C) := by
  apply connected_union ((overlapGraph S.supp).induce (C : Set Λ))
    (fun i : (C : Set Λ) => S.supp i) (S.support C)
  · intro x
    simp [Selections.support, supportUnion]
  · exact fun i => h i i.2
  · exact hc
  · intro i j hij
    change (overlapGraph S.supp).Adj i j at hij
    rw [overlapGraph, SimpleGraph.fromRel_adj] at hij
    rcases hij.2 with h | h
    · exact Finset.not_disjoint_iff.mp h
    · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h
      exact ⟨x, hx', hx⟩

theorem summand_support {r M : ℕ} {Q X : ℝ} {m : ℕ} {a : Λ → ℝ}
    (hl : S.IsLocal T u) (hb : S.HasBounds T u r M Q X m a) (hu : 0 < u)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (hn : S.smoothSummand T sel o P E c q ≠ 0) :
    o ∈ T.sites E ∧ T.sites E ⊆ P ∧ T.Connected P := by
  unfold Selections.smoothSummand at hn
  split at hn
  next hc =>
    rw [← hc.2.2.2, sites_tuple hl, hc.2.2.1]
    refine ⟨?_, Finset.Subset.rfl, ?_⟩
    · by_contra ho
      have hz : S.tupleAnchor c o = 0 := by
        unfold Selections.tupleAnchor
        have hzero : ∑ i, ∑ l ∈ c.2 i, S.anchor l o = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          apply Finset.sum_eq_zero
          intro l hl'
          by_contra hne
          apply ho
          rw [← hc.2.2.1]
          exact support_subset_tuple c i
            (Finset.mem_biUnion.mpr ⟨l, hl', hl.anchor_mem l o hne⟩)
        rw [hzero, zero_div]
      exact hn (by simp [hz])
    · rw [← hc.2.2.1]
      have hw : S.tupleWeight c q ≠ 0 := fun h => hn (by simp [h])
      unfold Selections.tupleWeight at hw
      have hconn : (tupleGraph S.support c).Connected := by
        by_contra h
        exact hw (by simp [Bg.Mayer.ursell_disconnected _ h])
      have hprod : ∀ i, S.weight (c.2 i) q ≠ 0 :=
        fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw) i (Finset.mem_univ _)
      have hcs (i : Fin (c.1 + 1)) : T.Connected (S.support (c.2 i)) := by
        apply connected_selection _ (hc.1 i).1
        intro l hl'
        apply hb.conn l
        intro ha
        obtain ⟨x, hx⟩ := hl.supp_nonempty l
        have hx' : x ∈ S.support (c.2 i) := Finset.mem_biUnion.mpr ⟨l, hl', hx⟩
        have hjet := hb.jet (c.2 i) (hc.1 i) x hx'
        have hv := jet_value hjet hu q
          (fun e he => hq e (hc.2.2.2 ▸ graph_subset_tuple c i he))
        have hp : ∏ l' ∈ c.2 i, a l' = 0 := Finset.prod_eq_zero hl' ha
        rw [hp, mul_zero] at hv
        exact hprod i (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))
      apply connected_of_overlap (fun i => S.support (c.2 i)) (S.tupleSupp c)
        (fun x => by simp [Selections.tupleSupp, tupleSupport]) hcs hconn
  next => exact (hn rfl).elim

theorem chord_local (E : Finset (EdgeOf G)) {q q' : Config G n}
    (h : ∀ x ∈ T.sites E, q x = q' x) (e : EdgeOf G) (he : e ∈ E) :
    T.diff q e = T.diff q' e := by
  unfold Periods.diff
  rw [h (T.tip e) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)),
    h e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))]

theorem chord_invariant (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config G n) (e : EdgeOf G) :
    ‖T.diff (rotConfig g q) e‖ = ‖T.diff q e‖ := by
  simp only [Periods.diff, rotConfig, rotSpin, Subtype.coe_mk, ← map_sub, g.norm_map]

end SigmaModel.LogSmooth

