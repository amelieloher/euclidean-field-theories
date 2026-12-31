module

public import YMFlow.M3.Proofs.FieldEnergyS.LogDetV
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import YMFlow.Lib.Graphs.XP1

/-!
# l.fieldenergy, Part B: the vacuum graphs of order `β^{-1}` and the coefficients of products (B:41-43, B:55)

`conn_bound`: for a connected valid graph the distance of every slot to a fixed slot is at most a constant times the sum of
the distances along the vertices and the lines, for every pseudometric on the slots. `order_vertices`: in a connected
valid graph of order `β^{-1}` with lines no vertex is `W_{∞,2}`, every vertex has a slot and the vertices of `-log|det|`
have at most two. `order_isolated`: without lines the graph is one vertex `W_{∞,2}`. `tc_prod`: the coefficients of a product
of functions are the `coefProdN` of their coefficients.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {n m : ℕ}

/-! ## Connected graphs -/

/-- The total length of a graph for a function of two slots. -/
def slen (Γ : VacGraph n m) (D : Fin m → Fin m → ℝ) : ℝ :=
  ∑ v, ∑ r, ∑ r', D (Γ.slots v r) (Γ.slots v r') + ∑ s, if s < Γ.pair s then D s (Γ.pair s) else 0

/-- The functions of two slots which are pseudometrics. -/
structure PMet (D : Fin m → Fin m → ℝ) : Prop where
  nn : ∀ s s', 0 ≤ D s s'
  symm : ∀ s s', D s s' = D s' s
  tri : ∀ s s' s'', D s s'' ≤ D s s' + D s' s''

theorem PMet.vertex_le {D : Fin m → Fin m → ℝ} (h : PMet D) (Γ : VacGraph n m) {s s' : Fin m} (hs : Γ.vert s = Γ.vert s') :
    D s s' ≤ slen Γ D := by
  obtain ⟨r, hr⟩ := exists_slot Γ (rfl : Γ.vert s = Γ.vert s)
  obtain ⟨r', hr'⟩ := exists_slot Γ hs.symm
  have a1 : D s s' ≤ ∑ r', D (Γ.slots (Γ.vert s) r) (Γ.slots (Γ.vert s) r') := by
    conv_lhs => rw [← hr, ← hr']
    exact Finset.single_le_sum (f := fun r' => D (Γ.slots (Γ.vert s) r) (Γ.slots (Γ.vert s) r')) (fun _ _ => h.nn _ _)
      (Finset.mem_univ r')
  have a2 := Finset.single_le_sum (f := fun r => ∑ r', D (Γ.slots (Γ.vert s) r) (Γ.slots (Γ.vert s) r'))
    (fun _ _ => Finset.sum_nonneg fun _ _ => h.nn _ _) (Finset.mem_univ r)
  have a3 := Finset.single_le_sum (f := fun v => ∑ r, ∑ r', D (Γ.slots v r) (Γ.slots v r'))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h.nn _ _) (Finset.mem_univ (Γ.vert s))
  have a4 : 0 ≤ ∑ s, if s < Γ.pair s then D s (Γ.pair s) else 0 :=
    Finset.sum_nonneg fun s _ => by split_ifs; exacts [h.nn _ _, le_rfl]
  unfold slen
  exact (a1.trans (a2.trans a3)).trans (le_add_of_nonneg_right a4)

theorem PMet.slen_nonneg {D : Fin m → Fin m → ℝ} (h : PMet D) (Γ : VacGraph n m) : 0 ≤ slen Γ D :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h.nn _ _)
    (Finset.sum_nonneg fun s _ => by split_ifs; exacts [h.nn _ _, le_rfl])

theorem PMet.line_le {D : Fin m → Fin m → ℝ} (h : PMet D) {Γ : VacGraph n m} (hv : Γ.IsValid) (s : Fin m) :
    D s (Γ.pair s) ≤ slen Γ D := by
  have key : ∀ t, t < Γ.pair t → D t (Γ.pair t) ≤ slen Γ D := fun t ht => by
    have b1 := Finset.single_le_sum (f := fun s => if s < Γ.pair s then D s (Γ.pair s) else 0)
      (fun s _ => by split_ifs; exacts [h.nn _ _, le_rfl]) (Finset.mem_univ t)
    simp only [if_pos ht] at b1
    exact b1.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => h.nn _ _))
  rcases lt_trichotomy s (Γ.pair s) with hs | hs | hs
  · exact key s hs
  · exact absurd hs.symm (hv.2.1 s)
  · have := key (Γ.pair s) (by rw [hv.1 s]; exact hs)
    rw [hv.1 s] at this
    rwa [h.symm]

/-- **The distances in a connected graph.** -/
theorem conn_bound {Γ : VacGraph n m} (hv : Γ.IsValid) (hc : Γ.IsConnected) (s₀ : Fin m) :
    ∃ k : ℝ, 0 < k ∧ ∀ D : Fin m → Fin m → ℝ, PMet D → ∑ s, D s s₀ ≤ k * slen Γ D := by
  have step : ∀ v, ∃ k : ℝ, 0 ≤ k ∧ ∀ D : Fin m → Fin m → ℝ, PMet D → ∀ s, Γ.vert s = v → D s s₀ ≤ k * slen Γ D := by
    intro v
    obtain ⟨p⟩ := hc.preconnected v (Γ.vert s₀)
    generalize hw : Γ.vert s₀ = w₀ at p
    induction p with
    | nil => exact ⟨1, zero_le_one, fun D hD s hs => by rw [one_mul]; exact hD.vertex_le Γ (hs.trans hw.symm)⟩
    | @cons v w z hvw _ ih =>
      obtain ⟨k, hk, ih⟩ := ih hw
      refine ⟨2 + k, by linarith, fun D hD s hs => ?_⟩
      have key : ∃ a b, Γ.vert a = v ∧ Γ.vert b = w ∧ ∀ D : Fin m → Fin m → ℝ, PMet D → D a b ≤ slen Γ D := by
        rw [SimpleGraph.fromRel_adj] at hvw
        rcases hvw.2 with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
        · exact ⟨t, Γ.pair t, h1, h2, fun D hD => hD.line_le hv t⟩
        · exact ⟨Γ.pair t, t, h2, h1, fun D hD => by rw [hD.symm]; exact hD.line_le hv t⟩
      obtain ⟨a, b, ha, hb, hab⟩ := key
      have c1 := hD.vertex_le Γ (hs.trans ha.symm)
      have c2 := hab D hD
      have c3 := ih D hD b hb
      have c4 := hD.tri s a s₀
      have c5 := hD.tri a b s₀
      linarith
  choose k hk hb using step
  refine ⟨1 + ∑ s, k (Γ.vert s), add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => hk _), fun D hD => ?_⟩
  have h1 : ∑ s, D s s₀ ≤ ∑ s, k (Γ.vert s) * slen Γ D := Finset.sum_le_sum fun s _ => hb _ D hD s rfl
  rw [← Finset.sum_mul] at h1
  have := hD.slen_nonneg Γ
  linarith

/-! ## The order of a graph -/

/-- Every vertex of a connected graph with lines has a slot. -/
theorem deg_pos {Γ : VacGraph n m} (hc : Γ.IsConnected) (hm : 0 < m) (v : Fin n) : 0 < Γ.deg v := by
  suffices h : ∃ s, Γ.vert s = v by
    obtain ⟨s, hs⟩ := h
    exact Finset.card_pos.2 ⟨s, by simpa using hs⟩
  by_cases hv : v = Γ.vert ⟨0, hm⟩
  · exact ⟨_, hv.symm⟩
  obtain ⟨p⟩ := hc.preconnected v (Γ.vert ⟨0, hm⟩)
  cases p with
  | nil => exact absurd rfl hv
  | cons h _ =>
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨t, h1, -⟩ | ⟨t, -, h2⟩
    · exact ⟨t, h1⟩
    · exact ⟨_, h2⟩

/-- The order, vertex by vertex. -/
theorem order_sum (Γ : VacGraph n m) (ho : Γ.order2 = -2) :
    ∑ v, ((Γ.deg v : ℤ) - (if Γ.kind v = .phi then 2 else 0) + if Γ.kind v = .w2 then 2 else 0) = 2 := by
  have h1 : (∑ v, (Γ.deg v : ℤ)) = m := by exact_mod_cast Lib.Graphs.sum_deg Γ
  have h2 : ∀ κ, (∑ v, if Γ.kind v = κ then (2 : ℤ) else 0) = 2 * Γ.numKind κ := fun κ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h2]
  unfold VacGraph.order2 at ho
  linarith

/-- **The vertices of the graphs with lines.** -/
theorem order_vertices {Γ : VacGraph n m} (hv : Γ.IsValid) (hc : Γ.IsConnected) (ho : Γ.order2 = -2) (hm : 0 < m)
    (v : Fin n) : 0 < Γ.deg v ∧ Γ.kind v ≠ .w2 ∧ (Γ.kind v = .logdet → Γ.deg v ≤ 2) := by
  have h0 : ∀ w, (1 : ℤ) ≤ (Γ.deg w : ℤ) - (if Γ.kind w = .phi then 2 else 0) + if Γ.kind w = .w2 then 2 else 0 := fun w => by
    have h1 := deg_pos hc hm w
    by_cases hp : Γ.kind w = .phi
    · have h2 := hv.2.2 w hp
      simp only [hp, if_true, reduceCtorEq, if_false]; omega
    · simp only [hp, if_false]
      split_ifs <;> omega
  have h1 := Finset.single_le_sum (f := fun w => (Γ.deg w : ℤ) - (if Γ.kind w = .phi then 2 else 0) +
    if Γ.kind w = .w2 then 2 else 0) (fun w _ => zero_le_one.trans (h0 w)) (Finset.mem_univ v)
  rw [order_sum Γ ho] at h1
  have hd := deg_pos hc hm v
  refine ⟨hd, fun hk => ?_, fun hk => ?_⟩
  · simp only [hk, reduceCtorEq, if_false, if_true] at h1; omega
  · simp only [hk, reduceCtorEq, if_false] at h1; omega

/-- **The graphs without lines.** -/
theorem order_isolated {Γ : VacGraph n 0} (hc : Γ.IsConnected) (ho : Γ.order2 = -2) : n = 1 ∧ ∀ v, Γ.kind v = .w2 := by
  have hd : ∀ v, Γ.deg v = 0 := fun v => Nat.eq_zero_of_le_zero ((Finset.card_le_univ _).trans (by simp))
  have hs : ∀ v w : Fin n, v = w := fun v w => by
    obtain ⟨p⟩ := hc.preconnected v w
    cases p with
    | nil => rfl
    | cons h _ =>
      rw [SimpleGraph.fromRel_adj] at h
      rcases h.2 with ⟨t, -⟩ | ⟨t, -⟩ <;> exact t.elim0
  obtain ⟨v₀⟩ := hc.nonempty
  have hn : n = 1 := by
    have : Fintype.card (Fin n) = 1 := Fintype.card_eq_one_iff.2 ⟨v₀, fun w => hs w v₀⟩
    simpa using this
  refine ⟨hn, fun v => ?_⟩
  have h1 := order_sum Γ ho
  rw [Finset.sum_eq_single v (fun w _ h => absurd (hs w v) h) fun h => absurd (Finset.mem_univ v) h, hd v] at h1
  by_contra hk
  rw [if_neg hk] at h1
  split_ifs at h1 <;> simp at h1

/-! ## The coefficients of products -/

theorem coefProdN_eq {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ) (j : ℕ) :
    coefProdN f j = PowerSeries.coeff j (∏ k, PowerSeries.mk (f k)) := by
  rw [PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]
  unfold coefProdN
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun c _ => Finsupp.equivFunOnFinite.symm fun k => (c k : ℕ)) (fun c hc => ?_) (fun c _ c' _ h => ?_)
    (fun l hl => ?_) fun c _ => rfl
  · rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finset.mem_filter.1 hc).2, Finset.subset_univ _⟩
  · funext k
    have := DFunLike.congr_fun h k
    exact Fin.ext this
  · rw [Finset.mem_finsuppAntidiag] at hl
    have h1 : ∀ k, l k < j + 1 := fun k =>
      Nat.lt_succ_of_le ((Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hl.1.le)
    exact ⟨fun k => ⟨l k, h1 k⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl.1⟩, Finsupp.ext fun _ => rfl⟩

/-- **The coefficients of a product of functions.** -/
theorem tc_prod {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} (hf : ∀ k, ContDiffAt ℝ 2 (f k) 0) {j : ℕ} (hj : j ≤ 2) :
    taylorCoeff j (fun s => ∏ k, f k s) = coefProdN (fun k i => taylorCoeff i (f k)) j := by
  rw [coefProdN_eq]
  suffices h : ∀ S : Finset ι, ∀ j ≤ 2, taylorCoeff j (fun s => ∏ k ∈ S, f k s) =
      PowerSeries.coeff j (∏ k ∈ S, PowerSeries.mk fun i => taylorCoeff i (f k)) from h _ j hj
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro j _
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    exact YMFlow.Lib.Misc.tc_const _ _
  | insert a S ha ih =>
    intro j hj
    simp only [Finset.prod_insert ha]
    rw [tc_mul2 (hf a) (contDiffAt_prod fun k _ => hf k) hj, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [PowerSeries.coeff_mk, ih q.2 (by have := Finset.mem_antidiagonal.1 hq; omega)]

end YMFlow.M3.Proofs.FieldEnergyS
