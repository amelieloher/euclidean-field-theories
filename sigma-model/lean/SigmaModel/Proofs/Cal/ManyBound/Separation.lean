module

public import SigmaModel.Proofs.Cal.ManyBound.Geometry
public import SigmaModel.Proofs.Cal.ManyBound.Runs

/-!
# The paths of separated windows
For `CalManyBound`, P2:L4780–4793. A disagreement of two runs with the same input comes along a
path of failing labels (the property `Spreads`). If the selection is the union over separated
windows, a path from one window cannot reach the labels of another, so the run on the union agrees
there with the run on the selection of that window. Against the run on all labels the path has to
leave the selection of its window, hence is long, and its initial pieces for different windows are
disjoint.
-/

public section

open MeasureTheory

namespace SigmaModel.CalManyBound

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The conclusion of `Spreads` for two runs with the same input and the failing labels F. -/
@[expose] def Witness (d : StepData X Y (Site R R) J n) (A : Finset (Site R R))
    (S T F : Finset J) : Prop :=
  ∃ l : List J, l.Nodup ∧ l.IsChain (squareAdjacent d.rules) ∧ (∀ j ∈ l, j ∈ F) ∧
    (∃ j ∈ l.head?, ((d.rules j).patch ∩ A).Nonempty) ∧
    ∃ j ∈ l.getLast?, ∃ k ∈ neighbours d.rules j, ¬ (k ∈ S ↔ k ∈ T)

omit [DecidableEq X] [DecidableEq Y] in
theorem ae_witness (hr : RuleProperties d C P c₀ cPath) {G : Cal.Simulator d} (hG : G.Valid d)
    (hs : G.Spreads d) (S T : Finset J) (A : Finset (Site R R)) :
    ∀ᵐ z ∂d.input.prod (Cal.seedLaw d),
      ¬ d.Agree A (Cal.simOutput d G S z.1 z.2) (Cal.simOutput d G T z.1 z.2) →
      Witness d A S T (failed G S z ∪ failed G T z) := by
  have : SFinite d.input := sfinite_input
  have : IsProbabilityMeasure (Cal.seedLaw d) := probability_seedLaw hr
  have hm : MeasurableSet {z : State X Y n × Cal.Seeds d |
      ¬ d.Agree A (Cal.simOutput d G S z.1 z.2) (Cal.simOutput d G T z.1 z.2) →
      Witness d A S T (failed G S z ∪ failed G T z)} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_differ hr hG S T A).compl.union
      (measurableSet_failed₂ hG S T fun F F' => Witness d A S T (F ∪ F'))
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [ae_inWeight hr] with r hw
  filter_upwards [hs r r hw hw] with u hu hne
  have hrr : ∀ B, d.Agree B r r := fun _ _ _ => rfl
  obtain ⟨l, hnd, hc, hF, hhead, j, hj, k, hk, h⟩ := hu S T A (hrr A) hne
  exact ⟨l, hnd, hc, hF, hhead, j, hj, k, hk, h.resolve_right fun h' => h'.2 (hrr _)⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] in
theorem mem_selectNear {j : J} {A : Finset (Site R R)} {radius : ℕ} :
    j ∈ Cal.selectNear d A radius ↔
      ∃ y ∈ (d.rules j).patch, ∃ x ∈ A, siteDist y x ≤ radius := by
  unfold Cal.selectNear Compact.neighbourhood
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]

variable {ρ K m radius : ℕ} {A : Fin m → Finset (Site R R)}

/-- Sites of different windows are far from each other. -/
theorem far (hdis : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3 * radius))
      (Compact.neighbourhood (A b) (3 * radius)))
    {a b : Fin m} {x y : Site R R} (hx : x ∈ A a) (hy : y ∈ A b)
    (h : siteDist x y ≤ 3 * radius) : a = b := by
  by_contra hne
  have h1 : y ∈ Compact.neighbourhood (A a) (3 * radius) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, (siteDist_symm _ _).trans_le h⟩
  have h2 : y ∈ Compact.neighbourhood (A b) (3 * radius) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy,
      (siteDist_zero y).trans_le (Nat.zero_le _)⟩
  exact Finset.disjoint_left.mp (hdis a b hne) h1 h2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] in
/-- Two labels close to each other belong to the selection of only one window. -/
theorem same_window (hdis : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3 * radius))
      (Compact.neighbourhood (A b) (3 * radius)))
    (hρ : 12 * ρ ≤ radius) {a b : Fin m} {j k : J}
    (hj : j ∈ Cal.selectNear d (A a) radius) (hk : k ∈ Cal.selectNear d (A b) radius)
    (hjk : ∀ y ∈ (d.rules j).patch, ∀ w ∈ (d.rules k).patch, siteDist y w ≤ 12 * ρ) :
    a = b := by
  obtain ⟨y, hy, x, hx, hyx⟩ := mem_selectNear.mp hj
  obtain ⟨w, hw, x', hx', hwx⟩ := mem_selectNear.mp hk
  refine far hdis hx hx' ?_
  have h1 := CompactLocalCentres.siteDist_triangle x y x'
  have h2 := CompactLocalCentres.siteDist_triangle y w x'
  have h3 := hjk y hy w hw
  rw [siteDist_symm x y] at h1
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- No path of the selection of the union leaves the selection of its window. -/
theorem no_witness (hdis : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3 * radius))
      (Compact.neighbourhood (A b) (3 * radius)))
    (h : Shape d ρ K) (hρ : 12 * ρ ≤ radius) (a : Fin m) {F : Finset J}
    (hF : F ⊆ Finset.univ.biUnion fun b => Cal.selectNear d (A b) radius) :
    ¬ Witness d (A a) (Finset.univ.biUnion fun b => Cal.selectNear d (A b) radius)
      (Cal.selectNear d (A a) radius) F := by
  rintro ⟨l, -, hc, hlF, ⟨j₀, hj₀, hmeet⟩, e, he, k, hk, hne⟩
  set S := Finset.univ.biUnion fun b => Cal.selectNear d (A b) radius with hS
  have hsub : Cal.selectNear d (A a) radius ⊆ S := fun j hj =>
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩
  have step : ∀ j ∈ Cal.selectNear d (A a) radius, ∀ i ∈ S,
      (∀ y ∈ (d.rules j).patch, ∀ w ∈ (d.rules i).patch, siteDist y w ≤ 12 * ρ) →
      i ∈ Cal.selectNear d (A a) radius := by
    intro j hj i hi hji
    obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.mp hi
    obtain rfl := same_window hdis hρ hj hb hji
    exact hb
  have along : ∀ (t : List J) (j : J), (j :: t).IsChain (squareAdjacent d.rules) →
      (∀ i ∈ j :: t, i ∈ S) → j ∈ Cal.selectNear d (A a) radius →
      ∀ i ∈ j :: t, i ∈ Cal.selectNear d (A a) radius := by
    intro t
    induction t with
    | nil =>
      intro j _ _ hj i hi
      rw [List.mem_singleton] at hi
      exact hi ▸ hj
    | cons b t ih =>
      intro j hc hS' hj i hi
      rw [List.isChain_cons_cons] at hc
      have hb : b ∈ Cal.selectNear d (A a) radius := by
        refine step j hj b (hS' b (by simp)) fun y hy w hw => ?_
        have := near_adjacent h hc.1 (x := y) (D := 4 * ρ) (fun z hz => dist_patch h hy hz) w hw
        omega
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hj
      · exact ih b hc.2 (fun i hi => hS' i (List.mem_cons_of_mem _ hi)) hb i hi
  obtain ⟨t, rfl⟩ : ∃ t, l = j₀ :: t := by
    cases l with
    | nil => simp at hj₀
    | cons a t => exact ⟨t, by rw [Option.mem_some_iff.mp hj₀]⟩
  have h0 : j₀ ∈ Cal.selectNear d (A a) radius := by
    obtain ⟨z, hz⟩ := hmeet
    rw [Finset.mem_inter] at hz
    exact mem_selectNear.mpr ⟨z, hz.1, z, hz.2, (siteDist_zero z).trans_le (Nat.zero_le _)⟩
  have hel : e ∈ Cal.selectNear d (A a) radius :=
    along t j₀ hc (fun i hi => hF (hlF i hi)) h0 e (List.mem_of_mem_getLast? he)
  have hk' : k ∈ S ∧ k ∉ Cal.selectNear d (A a) radius := by
    by_cases hka : k ∈ Cal.selectNear d (A a) radius
    · exact (hne (iff_of_true (hsub hka) hka)).elim
    · exact ⟨by_contra fun hkS => hne (iff_of_false hkS hka), hka⟩
  refine hk'.2 (step e hel k hk'.1 fun y hy w hw => ?_)
  have := near_neighbour h hk (x := y) (D := 4 * ρ) (fun z hz => dist_patch h hy hz) w hw
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A path from a window which disagrees with the run on all labels contains N labels close to
the window. -/
theorem long_path (h : Shape d ρ K) {N : ℕ} (hN : 1 ≤ N) (hρN : 8 * ρ * N ≤ radius)
    (a : Fin m) {S F : Finset J}
    (hS : Cal.selectNear d (A a) radius ⊆ S)
    (w : Witness d (A a) Finset.univ S F) :
    ∃ p ∈ paths d (A a) N, p.Nodup ∧ p.length = N ∧ (∀ j ∈ p, j ∈ F) ∧
      ∀ j ∈ p, ∃ x ∈ A a, ∀ y ∈ (d.rules j).patch, siteDist x y ≤ 8 * ρ * N := by
  obtain ⟨l, hnd, hc, hlF, ⟨j₀, hj₀, hmeet⟩, e, he, k, hk, hne⟩ := w
  obtain ⟨t, rfl⟩ : ∃ t, l = j₀ :: t := by
    cases l with
    | nil => simp at hj₀
    | cons a t => exact ⟨t, by rw [Option.mem_some_iff.mp hj₀]⟩
  obtain ⟨x, hx⟩ := hmeet
  rw [Finset.mem_inter] at hx
  have h0 : ∀ y ∈ (d.rules j₀).patch, siteDist x y ≤ 4 * ρ := fun y hy => dist_patch h hx.1 hy
  have hkS : k ∉ S := fun hkS => hne (iff_of_true (Finset.mem_univ _) hkS)
  have hlen : N < (j₀ :: t).length := by
    by_contra hle
    obtain ⟨w, hw⟩ := h.nonempty k
    have h1 := near_neighbour h hk (x := x) (D := 4 * ρ + 8 * ρ * t.length)
      (near_chain h t j₀ _ hc h0 e (List.mem_of_mem_getLast? he)) w hw
    have h2 : 8 * ρ * (j₀ :: t).length ≤ 8 * ρ * N :=
      Nat.mul_le_mul_left _ (not_lt.mp hle)
    rw [List.length_cons, Nat.mul_add, Nat.mul_one] at h2
    refine hkS (hS (mem_selectNear.mpr ⟨w, hw, x, hx.2, ?_⟩))
    rw [siteDist_symm]
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : (j₀ :: t).take (M + 1) = j₀ :: t.take M := rfl
  have hpc : (j₀ :: t.take M).IsChain (squareAdjacent d.rules) := hp ▸ hc.take (M + 1)
  have hpl : (j₀ :: t.take M).length = M + 1 := by
    rw [← hp, List.length_take]
    omega
  refine ⟨j₀ :: t.take M, mem_paths hpc ⟨x, Finset.mem_inter.mpr hx⟩ hpl,
    hp ▸ hnd.sublist (List.take_sublist _ _), hpl,
    fun j hj => hlF j (List.mem_of_mem_take (hp.symm ▸ hj)), fun j hj => ⟨x, hx.2, fun y hy => ?_⟩⟩
  have h1 := near_chain h _ _ _ hpc h0 j hj y hy
  have h2 : 8 * ρ * (t.take M).length ≤ 8 * ρ * M :=
    Nat.mul_le_mul_left _ (List.length_take_le _ _)
  rw [Nat.mul_add, Nat.mul_one]
  omega

end SigmaModel.CalManyBound
