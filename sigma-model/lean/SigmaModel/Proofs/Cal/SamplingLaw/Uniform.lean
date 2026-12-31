module

public import SigmaModel.Proofs.Cal.SamplingLaw.Glue
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The glued field of uniform pieces is uniform, P2:L4586–4592

Independent uniform corners, sides and faces glue to the uniform law of the spin field.
-/

public section

namespace SigmaModel.CalSamplingLaw

open Cal Compact MeasureTheory

variable {K R n : ℕ}

/-- The law of independent uniform side values. -/
@[expose] noncomputable def sidesUnif (R K n : ℕ) [NeZero (R / K)] : Measure (Sides R K n) :=
  Measure.pi fun y => Measure.pi fun i => productUnif (Box (sideLen y i) 0) n

/-- The law of independent uniform face values. -/
@[expose] noncomputable def facesUnif (R K n : ℕ) [NeZero (R / K)] : Measure (Faces R K n) :=
  Measure.pi fun y => productUnif (Box (sideLen y 0) (sideLen y 1)) n

/-- The law of independent uniform corners. -/
@[expose] noncomputable def cornersUnif (R K n : ℕ) [NeZero (R / K)] :
    Measure (Site (R / K) (R / K) → Sph n) :=
  Measure.pi fun _ => sphUnif n

theorem isProbabilityMeasure_productUnif (n : ℕ) [IsProbabilityMeasure (sphUnif n)]
    (ι : Type*) [Fintype ι] : IsProbabilityMeasure (productUnif ι n) := by
  unfold productUnif
  infer_instance

attribute [local instance] isProbabilityMeasure_productUnif

instance [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)] :
    IsProbabilityMeasure (cornersUnif R K n) := by
  unfold cornersUnif
  infer_instance

instance [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)] :
    IsProbabilityMeasure (sidesUnif R K n) := by
  unfold sidesUnif
  infer_instance

instance [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)] :
    IsProbabilityMeasure (facesUnif R K n) := by
  unfold facesUnif
  infer_instance

private theorem measurable_boxRead' {α : Type*} [MeasurableSpace α] {a b : ℕ}
    {q : α → Config (Box a b) n} {v : α → Sph n} (hq : Measurable q) (hv : Measurable v)
    (x y : ℕ) : Measurable (fun w => boxRead (q w) x y (v w)) := by
  unfold boxRead
  split_ifs
  · exact (measurable_pi_apply _).comp hq
  all_goals exact hv

theorem measurable_glue :
    Measurable fun z : (Site (R / K) (R / K) → Sph n) × (Sides R K n × Faces R K n) =>
      (glue z.1 z.2.1 z.2.2 : Config (Site R R) n) := by
  refine Measurable.of_eval fun x => ?_
  have hc : Measurable fun z : (Site (R / K) (R / K) → Sph n) × (Sides R K n × Faces R K n) =>
      z.1 (owner R K x) := (measurable_pi_apply _).comp measurable_fst
  have hs (i : Fin 2) : Measurable fun z : (Site (R / K) (R / K) → Sph n) ×
      (Sides R K n × Faces R K n) => z.2.1 (owner R K x) i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply _).comp measurable_snd.fst)
  have hf : Measurable fun z : (Site (R / K) (R / K) → Sph n) × (Sides R K n × Faces R K n) =>
      z.2.2 (owner R K x) := (measurable_pi_apply _).comp measurable_snd.snd
  unfold glue
  split_ifs
  · exact hc
  · exact measurable_boxRead' (hs 0) hc _ _
  · exact measurable_boxRead' (hs 1) hc _ _
  · exact measurable_boxRead' hf hc _ _

private theorem prod_side_box {M : Type*} [CommMonoid M] (a : ℕ) (f : ℕ → M) :
    ∏ k : Box a 0, (if 0 < k.1.val ∧ k.1.val < a then f k.1.val else 1) =
      ∏ t ∈ Finset.Ico 1 a, f t := by
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_add, pow_one]
  rw [Fin.prod_univ_eq_prod_range (fun t => if 0 < t ∧ t < a then f t else 1),
    ← Finset.prod_filter]
  refine Finset.prod_congr (Finset.ext fun t => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

private theorem prod_face_box {M : Type*} [CommMonoid M] (a b : ℕ) (f : ℕ → ℕ → M) :
    ∏ k : Box a b, (if (0 < k.1.val ∧ k.1.val < a) ∧ (0 < k.2.val ∧ k.2.val < b)
      then f k.1.val k.2.val else 1) =
      ∏ i ∈ Finset.Ico 1 a, ∏ j ∈ Finset.Ico 1 b, f i j := by
  have line (m : ℕ) (g : ℕ → M) : ∏ t : Fin (m+1), (if 0 < t.val ∧ t.val < m then g t.val else 1)
      = ∏ t ∈ Finset.Ico 1 m, g t := by
    rw [Fin.prod_univ_eq_prod_range (fun t => if 0 < t ∧ t < m then g t else 1),
      ← Finset.prod_filter]
    refine Finset.prod_congr (Finset.ext fun t => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Fintype.prod_prod_type, ← line a]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · simp only [hi, and_self, true_and]
    exact line b _
  · simp only [hi, false_and, ite_false, Finset.prod_const_one]

variable [NeZero R] [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)]

theorem map_glue (hK : 2 ≤ K) :
    ((cornersUnif R K n).prod ((sidesUnif R K n).prod (facesUnif R K n))).map
      (fun z => glue z.1 z.2.1 z.2.2) = productUnif (Site R R) n := by
  classical
  have hK0 : 0 < K := by omega
  refine (Measure.pi_eq fun s hs => ?_).trans rfl |>.symm
  set A : Set (Site (R / K) (R / K) → Sph n) :=
    Set.univ.pi fun y => s (at_ y 0 0) with hA
  set B : Set (Sides R K n) := Set.univ.pi fun y => Set.univ.pi fun i => Set.univ.pi
    fun k : Box (sideLen y i) 0 =>
      if 0 < k.1.val ∧ k.1.val < sideLen y i then s (sideSite y i k.1.val) else Set.univ with hB
  set C : Set (Faces R K n) := Set.univ.pi fun y => Set.univ.pi
    fun k : Box (sideLen y 0) (sideLen y 1) =>
      if (0 < k.1.val ∧ k.1.val < sideLen y 0) ∧ (0 < k.2.val ∧ k.2.val < sideLen y 1)
      then s (at_ y k.1.val k.2.val) else Set.univ with hC
  have pre : (fun z : (Site (R / K) (R / K) → Sph n) × (Sides R K n × Faces R K n) =>
      glue z.1 z.2.1 z.2.2) ⁻¹' Set.univ.pi s = A ×ˢ (B ×ˢ C) := by
    ext ⟨c, us, uf⟩
    simp only [Set.mem_preimage, Set.mem_prod, hA, hB, hC, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun y => ?_, fun y i k => ?_, fun y k => ?_⟩
      · have h0 := width_two hK y 0
        have h1 := width_two hK y 1
        have := h (at_ y 0 0)
        rw [glue_at hK0 y (by omega) (by omega)] at this
        simpa only [ite_true] using this
      · split_ifs with hk
        swap
        · exact Set.mem_univ _
        have h0 := width_two hK y 0
        have h1 := width_two hK y 1
        obtain ⟨⟨t, ht⟩, ⟨z, hz⟩⟩ := k
        obtain rfl : z = 0 := by omega
        have := h (sideSite y i t)
        have t0 : t ≠ 0 := by
          dsimp only at hk
          omega
        match i with
        | 0 =>
          have ht' : t < sideLen y 0 := hk.2
          change glue c us uf (at_ y t 0) ∈ _ at this
          rw [glue_at hK0 y ht' (by omega)] at this
          simpa [t0, boxRead, ht] using this
        | 1 =>
          have ht' : t < sideLen y 1 := hk.2
          change glue c us uf (at_ y 0 t) ∈ _ at this
          rw [glue_at hK0 y (by omega) ht'] at this
          simpa [t0, boxRead, ht] using this
      · split_ifs with hk
        swap
        · exact Set.mem_univ _
        have := h (at_ y k.1.val k.2.val)
        rw [glue_at hK0 y hk.1.2 hk.2.2, ite_eq_right (by omega), ite_eq_right (by omega),
          boxRead, dite_eq_left k.1.isLt, dite_eq_left k.2.isLt] at this
        exact this
    · rintro ⟨hc, hs', hf⟩ x
      obtain ⟨ha, hb, hx⟩ := at_decomp hK0 x
      rw [← hx]
      set y := owner R K x
      set a := off1 R K x
      set b := off2 R K x
      rw [glue_at hK0 y ha hb]
      split_ifs with b0 a0 a0
      · rw [a0, b0]
        exact hc y
      · have := hs' y 0 (⟨a, by omega⟩, 0)
        rw [ite_eq_left (show 0 < a ∧ a < sideLen y 0 by omega)] at this
        rw [b0]
        simpa [boxRead, sideSite, Nat.lt_succ_of_lt ha] using this
      · have := hs' y 1 (⟨b, by omega⟩, 0)
        rw [ite_eq_left (show 0 < b ∧ b < sideLen y 1 by omega)] at this
        rw [a0]
        simpa [boxRead, sideSite, Nat.lt_succ_of_lt hb] using this
      · have := hf y (⟨a, by omega⟩, ⟨b, by omega⟩)
        rw [ite_eq_left (show (0 < a ∧ a < sideLen y 0) ∧ (0 < b ∧ b < sideLen y 1) by
          omega)] at this
        simpa [boxRead, Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hb] using this
  rw [Measure.map_apply measurable_glue (MeasurableSet.univ_pi hs), pre, Measure.prod_prod,
    Measure.prod_prod]
  have mA : cornersUnif R K n A = ∏ y : Site (R / K) (R / K), sphUnif n (s (at_ y 0 0)) := by
    rw [hA, cornersUnif, Measure.pi_pi]
  have mB : sidesUnif R K n B = ∏ y : Site (R / K) (R / K), ∏ i : Fin 2,
      ∏ t ∈ Finset.Ico 1 (sideLen y i), sphUnif n (s (sideSite y i t)) := by
    rw [hB, sidesUnif, Measure.pi_pi]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [productUnif, Measure.pi_pi]
    refine (Finset.prod_congr rfl fun k _ => ?_).trans
      (prod_side_box (sideLen y i) fun t => sphUnif n (s (sideSite y i t)))
    split_ifs
    · rfl
    · exact measure_univ
  have mC : facesUnif R K n C = ∏ y : Site (R / K) (R / K),
      ∏ i ∈ Finset.Ico 1 (sideLen y 0), ∏ j ∈ Finset.Ico 1 (sideLen y 1),
        sphUnif n (s (at_ y i j)) := by
    rw [hC, facesUnif, Measure.pi_pi]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [productUnif, Measure.pi_pi]
    refine (Finset.prod_congr rfl fun k _ => ?_).trans
      (prod_face_box (sideLen y 0) (sideLen y 1) fun i j => sphUnif n (s (at_ y i j)))
    split_ifs
    · rfl
    · exact measure_univ
  rw [mA, mB, mC, prod_sites (K := K) hK0 (fun x => sphUnif n (s x)), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y _ => ?_
  have h0 := width_two hK y 0
  have h1 := width_two hK y 1
  rw [prod_cell (fun i j => sphUnif n (s (at_ y i j))) (by omega) (by omega), Fin.prod_univ_two]
  simp only [sideSite, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_assoc]

end SigmaModel.CalSamplingLaw
