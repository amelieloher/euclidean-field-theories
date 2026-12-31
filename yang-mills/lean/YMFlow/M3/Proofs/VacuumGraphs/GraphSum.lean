module

public import YMFlow.M3.Proofs.VacuumGraphs.Contract
public import YMFlow.M3.Proofs.VacuumGraphs.Orbit

/-!
# The sum of the connected vacuum graphs of order `β^{-1}` (B:41-43, `h = 2`)

For a vertex function `vx` and a symmetric line `C`, the sum over the encodings of the connected valid graphs of order
`β^{-1}` (weighted by `1/classCard`) of their values is, by orbit-stabiliser, the sum of `(-1)^{n+1}/(n! m!)` times the
contractions; summed over the lines these are the moments `mom1` (one vertex) and `mom2 - mom1 mom1` (two vertices).
-/

@[expose] public section

noncomputable section

open Finset

open scoped Classical

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow

variable {ι : Type} [Fintype ι] (vx : VKind → (d : ℕ) → (Fin d → ι) → ℝ) (C : ι → ι → ℝ)

/-- The sum of the values of the connected vacuum graphs of order `β^{-1}` (the body of `graphSumT` at `h = 2`). -/
def absGraphSum : ℝ :=
  ∑ nm ∈ range (2 * (2 - 1) + 1) ×ˢ range (6 * (2 - 1) + 1), ∑ Γ : VacGraph nm.1 nm.2,
    if Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = 2 * (1 - ((2 : ℕ) : ℤ)) then
      (-1 : ℝ) ^ (nm.1 + 1) / Γ.symOrder * absContr vx C Γ / Γ.classCard
    else 0

theorem isConnected_zero {m : ℕ} (Γ : VacGraph 0 m) : ¬ Γ.IsConnected := fun h =>
  (h.nonempty.some).elim0

theorem isConnected_one {m : ℕ} (Γ : VacGraph 1 m) : Γ.IsConnected :=
  ⟨fun u v => Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u⟩

theorem isConnected_two {m : ℕ} (Γ : VacGraph 2 m) :
    Γ.IsConnected ↔ ∃ s, Γ.vert s ≠ Γ.vert (Γ.pair s) := by
  unfold VacGraph.IsConnected
  constructor
  · intro h
    obtain ⟨p⟩ := h.preconnected 0 1
    obtain ⟨d, -, h0, h1⟩ := p.exists_boundary_dart {0} (by simp) (by simp)
    have hadj := d.adj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
    · exact ⟨s, by rw [hs1, hs2]; exact hadj.1⟩
    · exact ⟨s, by rw [hs1, hs2]; exact hadj.1.symm⟩
  · rintro ⟨s, hs⟩
    have hadj : ∀ u v : Fin 2, u ≠ v →
        (SimpleGraph.fromRel fun v w => ∃ s, Γ.vert s = v ∧ Γ.vert (Γ.pair s) = w).Adj u v := by
      intro u v huv
      rw [SimpleGraph.fromRel_adj]
      refine ⟨huv, ?_⟩
      have key : (u = Γ.vert s ∧ v = Γ.vert (Γ.pair s)) ∨ (v = Γ.vert s ∧ u = Γ.vert (Γ.pair s)) := by
        revert huv hs
        generalize Γ.vert s = a
        generalize Γ.vert (Γ.pair s) = b
        fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> simp
      rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨s, rfl, rfl⟩
      · exact Or.inr ⟨s, rfl, rfl⟩
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · rw [huv]
    · exact (hadj u v huv).reachable

theorem isValid_iff {n m : ℕ} (kind : Fin n → VKind) (vert : Fin m → Fin n) (pair : Fin m → Fin m) :
    VacGraph.IsValid ((kind, vert, pair) : VacGraph n m) ↔
      IsPair pair ∧ ∀ v, kind v = .phi → 3 ≤ VacGraph.deg ((kind, vert, id) : VacGraph n m) v := by
  unfold VacGraph.IsValid IsPair
  exact and_assoc.symm

/-- The value over `classCard` is `(-1)^{n+1}/(n! m!)` times the contraction. -/
theorem value_div_classCard {n m : ℕ} (Γ : VacGraph n m) (x : ℝ) :
    (-1 : ℝ) ^ (n + 1) / Γ.symOrder * x / Γ.classCard =
      (-1 : ℝ) ^ (n + 1) / (n.factorial * m.factorial) * x := by
  have h := symOrder_mul_classCard Γ
  have h1 : (Γ.symOrder : ℝ) * Γ.classCard = n.factorial * m.factorial := by exact_mod_cast h
  have hs : (Γ.symOrder : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact absurd h1.symm (by positivity)
  have hc : (Γ.classCard : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact absurd h1.symm (by positivity)
  rw [← h1]
  field_simp

theorem numKind_eq {n m : ℕ} (Γ : VacGraph n m) (κ : VKind) :
    (Γ.numKind κ : ℤ) = ∑ v : Fin n, if Γ.kind v = κ then 1 else 0 := by
  rw [VacGraph.numKind, card_filter]
  push_cast
  rfl

/-- The conditions on a graph with one vertex of kind `κ` and `m` slots. -/
def cond1 (κ : VKind) (m : ℕ) : Prop :=
  (κ = .phi → 3 ≤ m) ∧
    2 * ((if κ = .phi then 1 else 0 : ℤ) - (if κ = .w2 then 1 else 0)) - (m : ℤ) = 2 * (1 - ((2 : ℕ) : ℤ))

/-- **The graphs with one vertex.** -/
theorem sum_graphs_one (hC : ∀ i j, C i j = C j i) (m : ℕ) :
    (∑ Γ : VacGraph 1 m, if Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = 2 * (1 - ((2 : ℕ) : ℤ)) then
        (-1 : ℝ) ^ (1 + 1) / Γ.symOrder * absContr vx C Γ / Γ.classCard else 0) =
      1 / m.factorial * ∑ κ : VKind, if cond1 κ m then mom1 vx C κ m else 0 := by
  simp only [value_div_classCard]
  rw [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) VKind).symm.sum_comp, mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  set kind := (Equiv.funUnique (Fin 1) VKind).symm κ
  set vert : Fin m → Fin 1 := default
  have hdeg : VacGraph.deg ((kind, vert, id) : VacGraph 1 m) 0 = m := by
    simp only [VacGraph.deg, VacGraph.vert]
    rw [show (univ.filter fun s : Fin m => vert s = 0) = univ from
      filter_true_of_mem fun s _ => Subsingleton.elim _ _, card_univ, Fintype.card_fin]
  have hk : kind 0 = κ := rfl
  have hc : ∀ pair : Fin m → Fin m,
      (VacGraph.IsValid ((kind, vert, pair) : VacGraph 1 m) ∧ VacGraph.IsConnected ((kind, vert, pair) : VacGraph 1 m) ∧
        VacGraph.order2 ((kind, vert, pair) : VacGraph 1 m) = 2 * (1 - ((2 : ℕ) : ℤ))) ↔
        IsPair pair ∧ cond1 κ m := by
    intro pair
    rw [isValid_iff, VacGraph.order2, numKind_eq, numKind_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [VacGraph.kind, isConnected_one, true_and, cond1, Fin.forall_fin_one, hdeg, hk]
    tauto
  simp only [hc]
  by_cases h1 : cond1 κ m
  · simp only [h1, and_true, if_true]
    have hm : ∀ pair : Fin m → Fin m, (if IsPair pair then
        (-1 : ℝ) ^ (1 + 1) / ((Nat.factorial 1 : ℝ) * m.factorial) *
          absContr vx C ((kind, vert, pair) : VacGraph 1 m) else 0) =
        1 / m.factorial * (if IsPair pair then absContr vx C ((kind, vert, pair) : VacGraph 1 m) else 0) :=
      fun _ => by split_ifs <;> simp
    rw [Fintype.sum_congr _ _ hm, ← mul_sum, sum_pair_one vx C hC kind vert, hk]
  · simp [h1]

/-- The number of maps `Fin m → Fin 2` with `d` points over `0`. -/
theorem card_vert_two (m d : ℕ) :
    (univ.filter fun vert : Fin m → Fin 2 => (univ.filter fun s => vert s = 0).card = d).card = m.choose d := by
  have h := card_powersetCard d (univ : Finset (Fin m))
  rw [card_univ, Fintype.card_fin] at h
  rw [← h]
  refine card_nbij' (fun vert => univ.filter fun s => vert s = 0) (fun S s => if s ∈ S then 0 else 1)
    ?_ ?_ ?_ ?_
  · intro vert hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv
    simp only [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, hv⟩
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    convert hS.2 using 2
    ext s; by_cases h : s ∈ S <;> simp [h]
  · intro vert _
    funext s
    by_cases h : vert s = 0
    · simp [h]
    · simp only [mem_filter, mem_univ, true_and, h, if_false]
      exact ((fin2_eq_iff _ _).2 (by simp [h])).symm
  · intro S _
    ext s; by_cases h : s ∈ S <;> simp [h]

/-- Summing a function of the degrees over the maps `Fin m → Fin 2`. -/
theorem sum_vert_two {m : ℕ} (kind : Fin 2 → VKind) (G : ℕ → ℕ → ℝ) :
    (∑ vert : Fin m → Fin 2, G (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 0)
        (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 1)) =
      ∑ d ∈ range (m + 1), (m.choose d : ℝ) * G d (m - d) := by
  have h1 : ∀ vert : Fin m → Fin 2, VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 1 =
      m - VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 0 := fun vert => by
    have := (bij_two ((kind, vert, id) : VacGraph 2 m)).2; omega
  simp only [h1]
  have hmaps : ∀ vert ∈ (univ : Finset (Fin m → Fin 2)),
      VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 0 ∈ range (m + 1) := fun vert _ => by
    have := (bij_two ((kind, vert, id) : VacGraph 2 m)).2
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to' hmaps (fun d => G d (m - d))]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 2
  exact card_vert_two m d

/-- The conditions on a connected graph with two vertices of kinds `κ₀, κ₁` and degrees `d₀, d₁`. -/
def cond2 (κ₀ κ₁ : VKind) (d₀ d₁ : ℕ) : Prop :=
  1 ≤ d₀ ∧ 1 ≤ d₁ ∧ (κ₀ = .phi → 3 ≤ d₀) ∧ (κ₁ = .phi → 3 ≤ d₁) ∧
    2 * ((if κ₀ = .phi then 1 else 0 : ℤ) + (if κ₁ = .phi then 1 else 0) - (if κ₀ = .w2 then 1 else 0) -
      (if κ₁ = .w2 then 1 else 0)) - ((d₀ + d₁ : ℕ) : ℤ) = 2 * (1 - ((2 : ℕ) : ℤ))

/-- With two vertices, the sum over the lines of the connected valid graphs of order `β^{-1}`. -/
theorem sum_pair_two_cond (hC : ∀ i j, C i j = C j i) {m : ℕ} (kind : Fin 2 → VKind) (vert : Fin m → Fin 2)
    (c : ℝ) :
    (∑ pair : Fin m → Fin m, if VacGraph.IsValid ((kind, vert, pair) : VacGraph 2 m) ∧
        VacGraph.IsConnected ((kind, vert, pair) : VacGraph 2 m) ∧
        VacGraph.order2 ((kind, vert, pair) : VacGraph 2 m) = 2 * (1 - ((2 : ℕ) : ℤ)) then
        c * absContr vx C ((kind, vert, pair) : VacGraph 2 m) else 0) =
      c * (if cond2 (kind 0) (kind 1) (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 0)
          (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 1) then
        mom2 vx C (kind 0) (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 0) (kind 1)
            (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 1) -
          mom1 vx C (kind 0) (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 0) *
            mom1 vx C (kind 1) (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 1) else 0) := by
  set Γ0 : VacGraph 2 m := (kind, vert, id) with hΓ0
  have hm := (bij_two Γ0).2
  set KO : Prop := (kind 0 = .phi → 3 ≤ Γ0.deg 0) ∧ (kind 1 = .phi → 3 ≤ Γ0.deg 1) ∧
    2 * ((if kind 0 = .phi then 1 else 0 : ℤ) + (if kind 1 = .phi then 1 else 0) - (if kind 0 = .w2 then 1 else 0) -
      (if kind 1 = .w2 then 1 else 0)) - ((Γ0.deg 0 + Γ0.deg 1 : ℕ) : ℤ) = 2 * (1 - ((2 : ℕ) : ℤ)) with hKOdef
  have hc : ∀ pair : Fin m → Fin m,
      (VacGraph.IsValid ((kind, vert, pair) : VacGraph 2 m) ∧
        VacGraph.IsConnected ((kind, vert, pair) : VacGraph 2 m) ∧
        VacGraph.order2 ((kind, vert, pair) : VacGraph 2 m) = 2 * (1 - ((2 : ℕ) : ℤ))) ↔
        (IsPair pair ∧ ∃ s, vert s ≠ vert (pair s)) ∧ KO := by
    intro pair
    rw [isValid_iff, isConnected_two, VacGraph.order2, numKind_eq, numKind_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, hKOdef, hm, Fin.forall_fin_two]
    simp only [VacGraph.kind, VacGraph.vert, VacGraph.pair]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      refine ⟨⟨h1, h4⟩, h2, h3, ?_⟩
      rw [← h5]; ring_nf
    · rintro ⟨⟨h1, h4⟩, h2, h3, h5⟩
      refine ⟨⟨h1, h2, h3⟩, h4, ?_⟩
      rw [← h5]; ring_nf
  simp only [hc]
  by_cases hKO : KO
  · by_cases hd : 1 ≤ Γ0.deg 0 ∧ 1 ≤ Γ0.deg 1
    · have hcond : cond2 (kind 0) (kind 1) (Γ0.deg 0) (Γ0.deg 1) := ⟨hd.1, hd.2, hKO⟩
      rw [if_pos hcond, ← sum_pair_two vx C hC kind vert, mul_sum]
      refine sum_congr rfl fun pair _ => ?_
      by_cases h : IsPair pair ∧ ∃ s, vert s ≠ vert (pair s)
      · rw [if_pos ⟨h, hKO⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.1), if_neg h, mul_zero]
    · have hcond : ¬ cond2 (kind 0) (kind 1) (Γ0.deg 0) (Γ0.deg 1) := fun h => hd ⟨h.1, h.2.1⟩
      rw [if_neg hcond, mul_zero]
      refine sum_eq_zero fun pair _ => if_neg fun h => ?_
      obtain ⟨s, hs⟩ := h.1.2
      apply hs
      have hall : ∀ t, vert t = vert s := by
        intro t
        by_contra hts
        apply hd
        have h0 : ∀ v : Fin 2, ∃ u, vert u = v := by
          intro v
          rcases (fin2_eq_iff (vert t) (vert s)).not.1 hts |> fun h => h with h'
          by_cases hv : v = vert s
          · exact ⟨s, hv.symm⟩
          · refine ⟨t, ?_⟩
            revert hv hts; generalize vert t = a; generalize vert s = b
            fin_cases v <;> fin_cases a <;> fin_cases b <;> simp
        have hpos : ∀ v : Fin 2, 1 ≤ Γ0.deg v := by
          intro v
          obtain ⟨u, hu⟩ := h0 v
          exact card_pos.2 ⟨u, by simp [hΓ0, VacGraph.vert, hu]⟩
        exact ⟨hpos 0, hpos 1⟩
      rw [hall s, hall (pair s)]
  · have hcond : ¬ cond2 (kind 0) (kind 1) (Γ0.deg 0) (Γ0.deg 1) := fun h => hKO h.2.2
    rw [if_neg hcond, mul_zero]
    exact sum_eq_zero fun pair _ => if_neg fun h => hKO h.2

/-- **The graphs with two vertices.** -/
theorem sum_graphs_two (hC : ∀ i j, C i j = C j i) (m : ℕ) :
    (∑ Γ : VacGraph 2 m, if Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = 2 * (1 - ((2 : ℕ) : ℤ)) then
        (-1 : ℝ) ^ (2 + 1) / Γ.symOrder * absContr vx C Γ / Γ.classCard else 0) =
      -1 / (2 * m.factorial) * ∑ κ₀ : VKind, ∑ κ₁ : VKind, ∑ d ∈ range (m + 1), (m.choose d : ℝ) *
        (if cond2 κ₀ κ₁ d (m - d) then mom2 vx C κ₀ d κ₁ (m - d) - mom1 vx C κ₀ d * mom1 vx C κ₁ (m - d)
          else 0) := by
  simp only [value_div_classCard]
  rw [Fintype.sum_prod_type, ← (piFinTwoEquiv fun _ => VKind).symm.sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun κ₀ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun κ₁ _ => ?_
  rw [Fintype.sum_prod_type]
  set kind := (piFinTwoEquiv fun _ => VKind).symm (κ₀, κ₁)
  have hk0 : kind 0 = κ₀ := rfl
  have hk1 : kind 1 = κ₁ := rfl
  simp only [sum_pair_two_cond vx C hC kind]
  rw [← mul_sum, sum_vert_two kind (fun d₀ d₁ => if cond2 (kind 0) (kind 1) d₀ d₁ then
    mom2 vx C (kind 0) d₀ (kind 1) d₁ - mom1 vx C (kind 0) d₀ * mom1 vx C (kind 1) d₁ else 0), hk0, hk1]
  congr 1
  norm_num

theorem univ_vkind : (univ : Finset VKind) = {.phi, .w1, .w2, .logh, .logdet} := by decide

/-- The vertices of `Y₁` (the terms of order `β^{-1/2}` of the exponent): the third derivative of `Φ` and the first
derivatives of `W_{∞,1}`, `-log 𝔥`, `-log|det|`. -/
def B1 : Fin 4 → VKind × ℕ := ![(.phi, 3), (.w1, 1), (.logh, 1), (.logdet, 1)]

/-- The vertices of `Y₂` (order `β^{-1}`): the fourth derivative of `Φ`, the second derivatives of `W_{∞,1}`,
`-log 𝔥`, `-log|det|`, and `W_{∞,2}`. -/
def B2 : Fin 5 → VKind × ℕ := ![(.phi, 4), (.w1, 2), (.logh, 2), (.logdet, 2), (.w2, 0)]

theorem sum_graphs_zero (m : ℕ) :
    (∑ Γ : VacGraph 0 m, if Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = 2 * (1 - ((2 : ℕ) : ℤ)) then
        (-1 : ℝ) ^ (0 + 1) / Γ.symOrder * absContr vx C Γ / Γ.classCard else 0) = 0 :=
  sum_eq_zero fun Γ _ => if_neg fun h => isConnected_zero Γ h.2.1

theorem absGraphSum_split (hC : ∀ i j, C i j = C j i) :
    absGraphSum vx C = ∑ m ∈ range 7, (1 / m.factorial * ∑ κ : VKind, if cond1 κ m then mom1 vx C κ m else 0) +
      ∑ m ∈ range 7, (-1 / (2 * m.factorial) * ∑ κ₀ : VKind, ∑ κ₁ : VKind, ∑ d ∈ range (m + 1),
        (m.choose d : ℝ) * (if cond2 κ₀ κ₁ d (m - d) then
          mom2 vx C κ₀ d κ₁ (m - d) - mom1 vx C κ₀ d * mom1 vx C κ₁ (m - d) else 0)) := by
  rw [absGraphSum, sum_product, show range (2 * (2 - 1) + 1) = ({0, 1, 2} : Finset ℕ) by decide,
    show range (6 * (2 - 1) + 1) = range 7 from rfl, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  dsimp only
  simp only [sum_graphs_zero, sum_graphs_one vx C hC, sum_graphs_two vx C hC, sum_const_zero, zero_add,
    ← sum_add_distrib]

theorem sum_vkind (f : VKind → ℝ) : ∑ κ, f κ = f .phi + f .w1 + f .w2 + f .logh + f .logdet := by
  rw [univ_vkind]
  simp only [sum_insert (show VKind.phi ∉ ({.w1, .w2, .logh, .logdet} : Finset VKind) by decide),
    sum_insert (show VKind.w1 ∉ ({.w2, .logh, .logdet} : Finset VKind) by decide),
    sum_insert (show VKind.w2 ∉ ({.logh, .logdet} : Finset VKind) by decide),
    sum_insert (show VKind.logh ∉ ({.logdet} : Finset VKind) by decide), sum_singleton]
  ring

theorem cond1_iff (κ : VKind) (m : ℕ) :
    cond1 κ m ↔ (κ = .phi ∧ m = 4) ∨ (κ = .w1 ∧ m = 2) ∨ (κ = .w2 ∧ m = 0) ∨ (κ = .logh ∧ m = 2) ∨
      (κ = .logdet ∧ m = 2) := by
  cases κ <;> simp [cond1] <;> omega

/-- The vertices of `Y₁`: kind and degree. -/
def InB1 (κ : VKind) (d : ℕ) : Prop :=
  (κ = .phi ∧ d = 3) ∨ (κ = .w1 ∧ d = 1) ∨ (κ = .logh ∧ d = 1) ∨ (κ = .logdet ∧ d = 1)

theorem cond2_iff (κ₀ κ₁ : VKind) (d₀ d₁ : ℕ) : cond2 κ₀ κ₁ d₀ d₁ ↔ InB1 κ₀ d₀ ∧ InB1 κ₁ d₁ := by
  cases κ₀ <;> cases κ₁ <;> simp [cond2, InB1] <;> omega

theorem part_one : (∑ m ∈ range 7, (1 / m.factorial * ∑ κ : VKind, if cond1 κ m then mom1 vx C κ m else 0)) =
    ∑ a : Fin 5, mom1 vx C (B2 a).1 (B2 a).2 / (B2 a).2.factorial := by
  simp only [sum_vkind, cond1_iff, sum_range_succ, sum_range_zero, Fin.sum_univ_five, B2, Matrix.cons_val,
    reduceCtorEq, true_and, false_and, or_false, false_or, if_false, add_zero, zero_add]
  norm_num [Nat.factorial]
  ring

theorem part_two : (∑ m ∈ range 7, (-1 / (2 * m.factorial) * ∑ κ₀ : VKind, ∑ κ₁ : VKind, ∑ d ∈ range (m + 1),
        (m.choose d : ℝ) * (if cond2 κ₀ κ₁ d (m - d) then
          mom2 vx C κ₀ d κ₁ (m - d) - mom1 vx C κ₀ d * mom1 vx C κ₁ (m - d) else 0))) =
    -(1 / 2) * ∑ a : Fin 4, ∑ b : Fin 4, (mom2 vx C (B1 a).1 (B1 a).2 (B1 b).1 (B1 b).2 -
      mom1 vx C (B1 a).1 (B1 a).2 * mom1 vx C (B1 b).1 (B1 b).2) / ((B1 a).2.factorial * (B1 b).2.factorial) := by
  simp only [sum_vkind, cond2_iff, InB1, sum_range_succ, sum_range_zero, Fin.sum_univ_four, B1, Matrix.cons_val,
    reduceCtorEq, true_and, false_and, or_false, false_or, and_false, if_false, mul_zero, add_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- **The sum of the connected vacuum graphs of order `β^{-1}`** as Gaussian moments:
`Σ_{B₂} mom1/d! - ½ Σ_{a,b ∈ B₁} (mom2 - mom1 mom1)/(d_a! d_b!)`, i.e. `E[Y₂] - ½ Var(Y₁)`. -/
theorem absGraphSum_eq (hC : ∀ i j, C i j = C j i) :
    absGraphSum vx C = ∑ a : Fin 5, mom1 vx C (B2 a).1 (B2 a).2 / (B2 a).2.factorial -
      1 / 2 * ∑ a : Fin 4, ∑ b : Fin 4, (mom2 vx C (B1 a).1 (B1 a).2 (B1 b).1 (B1 b).2 -
        mom1 vx C (B1 a).1 (B1 a).2 * mom1 vx C (B1 b).1 (B1 b).2) / ((B1 a).2.factorial * (B1 b).2.factorial) := by
  rw [absGraphSum_split vx C hC, part_one, part_two]
  ring

end YMFlow.M3.Proofs.VacuumGraphs
