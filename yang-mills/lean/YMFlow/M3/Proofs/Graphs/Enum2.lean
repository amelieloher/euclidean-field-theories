module

public import YMFlow.M3.Proofs.Graphs.Enum

/-!
# x.graphs, stage 6b: the graphs of order `β^{-1}`

With the standard pairing `stdP` of the slots the connected graphs of `frakF2` are, up to isomorphism, the seven graphs
of `graph_list`; the sum over the encodings with the weight `1/(n! m!)` gives the coefficients `1`, `½`, `⅛`, `-½`,
`-½`, `-1/12`, `-⅛`.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow Equiv

/-- The conditions of `frakF2`. -/
def Good {n m : ℕ} (Γ : VacGraph n m) : Prop := Γ.IsValid ∧ Γ.IsConnected ∧ Γ.order2 = -2

/-- The decidable form for at most two vertices. -/
def GoodD {n m : ℕ} (Γ : VacGraph n m) : Prop :=
  ((∀ s, Γ.pair (Γ.pair s) = s) ∧ (∀ s, Γ.pair s ≠ s) ∧ ∀ v, Γ.kind v = .phi → 3 ≤ Γ.deg v) ∧
    (n = 2 → ∃ s, Γ.vert s ≠ Γ.vert (Γ.pair s)) ∧ Γ.order2 = -2

instance {n m : ℕ} (Γ : VacGraph n m) : Decidable (GoodD Γ) := by unfold GoodD; infer_instance

theorem good_zero {m : ℕ} (Γ : VacGraph 0 m) : ¬ Good Γ := fun h =>
  (h.2.1.nonempty).elim fun v => v.elim0

theorem good_one {m : ℕ} (Γ : VacGraph 1 m) : Good Γ ↔ GoodD Γ := by
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  refine ⟨fun _ h => absurd h (by norm_num), fun _ => ?_⟩
  refine ⟨fun v w => ?_⟩
  rw [Subsingleton.elim v w]

theorem good_two {m : ℕ} (Γ : VacGraph 2 m) : Good Γ ↔ GoodD Γ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun _ => ?_, h3⟩
    by_contra hc
    push Not at hc
    obtain ⟨w⟩ := h2.preconnected 0 1
    have key : ∀ {a c : Fin 2}, (SimpleGraph.fromRel fun v w => ∃ s, Γ.vert s = v ∧ Γ.vert (Γ.pair s) = w).Walk a c → a = c := by
      intro a c w
      induction w with
      | nil => rfl
      | cons h _ ih =>
        obtain ⟨hne, ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
        · exact absurd (by rw [← hs1, ← hs2, hc s]) hne
        · exact absurd (by rw [← hs1, ← hs2, hc s]) hne
    exact absurd (key w) (by decide)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    obtain ⟨s, hs⟩ := h2 rfl
    have hadj : (SimpleGraph.fromRel fun v w => ∃ s, Γ.vert s = v ∧ Γ.vert (Γ.pair s) = w).Adj (Γ.vert s) (Γ.vert (Γ.pair s)) :=
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨hs, Or.inl ⟨s, rfl, rfl⟩⟩
    have h2 : ∀ v : Fin 2, v = Γ.vert s ∨ v = Γ.vert (Γ.pair s) := fun v => by omega
    have hr : ∀ v, (SimpleGraph.fromRel fun v w => ∃ s, Γ.vert s = v ∧ Γ.vert (Γ.pair s) = w).Reachable (Γ.vert s) v := fun v => by
      rcases h2 v with h | h
      · rw [h]
      · rw [h]; exact hadj.reachable
    exact ⟨fun v w => (hr v).symm.trans (hr w)⟩

/-! ## The finite checks -/

/-- The standard pairings. -/
def p2 : Fin 2 → Fin 2 := ![1, 0]
/-- The standard pairing of four slots. -/
def p4 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
/-- The standard pairing of six slots. -/
def p6 : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

theorem p2_mem : p2 ∈ Prs 2 := by decide
theorem p4_mem : p4 ∈ Prs 4 := by decide
theorem p6_mem : p6 ∈ Prs 6 := by decide +kernel

theorem card_prs2 : (Prs 2).card = 1 := by
  have h := card_prs 1 (by norm_num)
  norm_num [Nat.factorial] at h
  exact h

theorem card_prs4 : (Prs 4).card = 3 := by
  have h := card_prs 2 (by norm_num)
  rw [show 2 * 2 = 4 from rfl, show Nat.factorial 4 = 24 from rfl, show Nat.factorial 2 = 2 from rfl] at h
  omega

/-- `card_prs` with the number of slots as a variable. -/
theorem card_prs_of_eq {m l : ℕ} (hl : 0 < l) (hm : m = 2 * l) : (Prs m).card * (2 ^ l * l.factorial) = m.factorial := by
  subst hm
  exact card_prs l hl

theorem card_prs6 : (Prs 6).card = 15 := by
  -- The number of pairings is a variable `c` here, so that no kernel counts them one by one.
  have key : ∀ c : ℕ, c * (2 ^ 3 * Nat.factorial 3) = Nat.factorial 6 → c = 15 := by
    intro c h
    rw [show Nat.factorial 6 = 720 from rfl, show Nat.factorial 3 = 6 from rfl] at h
    omega
  exact key _ (card_prs_of_eq (by norm_num) (by norm_num))

/-! ## Invariance of the conditions -/

variable {n m : ℕ}

theorem deg_gMap (p : Perm (Fin n) × Perm (Fin m)) (Γ : VacGraph n m) (v : Fin n) :
    (gMap p Γ).deg (p.1 v) = Γ.deg v := by
  unfold VacGraph.deg
  symm
  refine Finset.card_bij (fun s _ => p.2 s) (fun s hs => ?_) (fun _ _ _ _ h => p.2.injective h) fun s hs => ?_
  · have h := (Finset.mem_filter.1 hs).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show p.1 (Γ.2.1 (p.2⁻¹ (p.2 s))) = p.1 v
    rw [prm_inv_self]; exact congrArg p.1 h
  · have h := (Finset.mem_filter.1 hs).2
    exact ⟨p.2⁻¹ s, Finset.mem_filter.2 ⟨Finset.mem_univ _, p.1.injective h⟩, prm_self_inv _ _⟩

theorem numKind_gMap (p : Perm (Fin n) × Perm (Fin m)) (Γ : VacGraph n m) (κ : VKind) :
    (gMap p Γ).numKind κ = Γ.numKind κ := by
  unfold VacGraph.numKind
  symm
  refine Finset.card_bij (fun v _ => p.1 v) (fun v hv => ?_) (fun _ _ _ _ h => p.1.injective h) fun v hv => ?_
  · have h := (Finset.mem_filter.1 hv).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show Γ.1 (p.1⁻¹ (p.1 v)) = κ
    rw [prm_inv_self]; exact h
  · exact ⟨p.1⁻¹ v, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩, prm_self_inv _ _⟩

theorem goodD_of (p : Perm (Fin n) × Perm (Fin m)) (Γ : VacGraph n m) (h : GoodD Γ) : GoodD (gMap p Γ) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  refine ⟨⟨fun s => ?_, fun s hs => ?_, fun v hv => ?_⟩, fun hn => ?_, ?_⟩
  · show p.2 (Γ.2.2 (p.2⁻¹ (p.2 (Γ.2.2 (p.2⁻¹ s))))) = s
    rw [prm_inv_self]
    exact (congrArg p.2 (h1 (p.2⁻¹ s))).trans (prm_self_inv _ _)
  · refine h2 (p.2⁻¹ s) (p.2.injective ?_)
    rw [prm_self_inv]; exact hs
  · have := h3 (p.1⁻¹ v) hv
    rwa [← deg_gMap p Γ, prm_self_inv] at this
  · obtain ⟨s, hs⟩ := h4 hn
    refine ⟨p.2 s, fun h => hs (p.1.injective ?_)⟩
    have h' : p.1 (Γ.2.1 (p.2⁻¹ (p.2 s))) = p.1 (Γ.2.1 (p.2⁻¹ (p.2 (Γ.2.2 (p.2⁻¹ (p.2 s)))))) := h
    rwa [prm_inv_self, prm_inv_self] at h'
  · unfold VacGraph.order2 at h5 ⊢
    rwa [numKind_gMap, numKind_gMap]

theorem gMap_inv (p : Perm (Fin n) × Perm (Fin m)) (Γ : VacGraph n m) : gMap p⁻¹ (gMap p Γ) = Γ := by
  letI := gAct n m
  exact inv_smul_smul p Γ

theorem goodD_gMap (p : Perm (Fin n) × Perm (Fin m)) (Γ : VacGraph n m) : GoodD (gMap p Γ) ↔ GoodD Γ :=
  ⟨fun h => by have := goodD_of p⁻¹ _ h; rwa [gMap_inv] at this, goodD_of p Γ⟩

/-! ## The sum over the encodings -/

/-- **The sum over the encodings of one size** from a classification at one pairing. -/
theorem sum_cls {ι : Type} [Fintype ι] [DecidableEq ι] (F : VacGraph n m → ℝ)
    (hF : ∀ (Γ : VacGraph n m) p, GoodD Γ → F (gMap p Γ) = F Γ) {f₀ : Fin m → Fin m} (h₀ : f₀ ∈ Prs m)
    (R : ι → VacGraph n m) (E : (Fin n → VKind) → (Fin m → Fin n) → Option ι) (Q : ι → ℕ)
    (h1 : ∀ κ σ, GoodD (κ, σ, f₀) ↔ (E κ σ).isSome)
    (h2 : ∀ κ σ i, E κ σ = some i → ∃ p, gMap p (κ, σ, f₀) = R i)
    (h3 : ∀ i, (Finset.univ.filter fun q : (Fin n → VKind) × (Fin m → Fin n) => E q.1 q.2 = some i).card = Q i) :
    (∑ Γ : VacGraph n m, if GoodD Γ then F Γ else 0) = (Prs m).card * ∑ i, (Q i : ℝ) * F (R i) := by
  set G : VacGraph n m → ℝ := fun Γ => if GoodD Γ then F Γ else 0 with hG
  have hGi : ∀ (Γ : VacGraph n m) (τ : Perm (Fin m)), Γ.2.2 ∈ Prs m → G (gMap (1, τ) Γ) = G Γ := fun Γ τ _ => by
    by_cases h : GoodD Γ
    · simp only [hG, if_pos h, if_pos ((goodD_gMap (1, τ) Γ).2 h), hF Γ _ h]
    · simp only [hG, if_neg h, if_neg fun q => h ((goodD_gMap (1, τ) Γ).1 q)]
  have e1 : ∑ Γ : VacGraph n m, G Γ = ∑ κ : Fin n → VKind, ∑ σ : Fin m → Fin n, ∑ f ∈ Prs m, G (κ, σ, f) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => if_neg fun h => hf ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1.1, h.1.2.1⟩
  have e2 : ∀ κ σ, G (κ, σ, f₀) = ∑ i, if E κ σ = some i then F (R i) else 0 := fun κ σ => by
    by_cases h : GoodD (κ, σ, f₀)
    · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ((h1 κ σ).1 h)
      obtain ⟨p, hp⟩ := h2 κ σ i hi
      rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun q => hj (Option.some.inj (q.symm.trans hi)))
        fun q => absurd (Finset.mem_univ i) q, if_pos hi, ← hp, hF _ p h]
      exact if_pos h
    · have hn : ∀ i, E κ σ ≠ some i := fun i q => h ((h1 κ σ).2 (by rw [q]; rfl))
      rw [Finset.sum_eq_zero fun i _ => if_neg (hn i)]
      exact if_neg h
  rw [e1, Finset.sum_congr rfl fun κ _ => sum_pairings h₀ G hGi κ, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type' (f := fun κ σ => G (κ, σ, f₀))]
  simp only [e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, h3, nsmul_eq_mul]

/-! ## The seven graphs -/

/-- The kinds of vertices of order one. -/
def X3 : VKind → Bool
  | .w1 => true
  | .logh => true
  | .logdet => true
  | _ => false

/-- The classification for one vertex with two slots. -/
def E12 (κ : Fin 1 → VKind) (_ : Fin 2 → Fin 1) : Option VKind := if X3 (κ 0) then some (κ 0) else none

/-- The classification for one vertex with four slots. -/
def E14 (κ : Fin 1 → VKind) (_ : Fin 4 → Fin 1) : Option Unit := if κ 0 = .phi then some () else none

/-- The classification for one vertex without slots. -/
def E10 (κ : Fin 1 → VKind) (_ : Fin 0 → Fin 1) : Option Unit := if κ 0 = .w2 then some () else none

/-- The classification for two vertices with two slots. -/
def E22 (κ : Fin 2 → VKind) (σ : Fin 2 → Fin 2) : Option (VKind × VKind) :=
  if X3 (κ 0) && X3 (κ 1) && σ 0 != σ 1 then some (κ 0, κ 1) else none

/-- The classification for two vertices with four slots. -/
def E24 (κ : Fin 2 → VKind) (σ : Fin 4 → Fin 2) : Option VKind :=
  if GoodD (κ, σ, p4) then if κ 0 = .phi then some (κ 1) else some (κ 0) else none

/-- The classification for two vertices with six slots: `true` for the graph all of whose lines join the two vertices. -/
def E26 (κ : Fin 2 → VKind) (σ : Fin 6 → Fin 2) : Option Bool :=
  if GoodD (κ, σ, p6) then some (decide (∀ s, σ s ≠ σ (p6 s))) else none

/-- The representatives for two vertices with six slots. -/
def R26 : Bool → VacGraph 2 6
  | true => (![.phi, .phi], ![0, 1, 0, 1, 0, 1], p6)
  | false => (![.phi, .phi], ![0, 0, 0, 1, 1, 1], p6)

theorem c10a : ∀ κ σ, GoodD (n := 1) (m := 0) (κ, σ, id) ↔ (E10 κ σ).isSome := by decide +kernel
theorem c10b : ∀ κ σ i, E10 κ σ = some i → ∃ p, gMap p (κ, σ, id) = (![.w2], 0, id) := by decide +kernel
theorem c10c : ∀ i, (Finset.univ.filter fun q : (Fin 1 → VKind) × (Fin 0 → Fin 1) => E10 q.1 q.2 = some i).card = 1 := by
  decide +kernel
theorem c12a : ∀ κ σ, GoodD (n := 1) (κ, σ, p2) ↔ (E12 κ σ).isSome := by decide +kernel
theorem c12b : ∀ κ σ i, E12 κ σ = some i → ∃ p, gMap p (κ, σ, p2) = (![i], 0, p2) := by decide +kernel
theorem c12c : ∀ i, (Finset.univ.filter fun q : (Fin 1 → VKind) × (Fin 2 → Fin 1) => E12 q.1 q.2 = some i).card =
    if X3 i then 1 else 0 := by decide +kernel
theorem c14a : ∀ κ σ, GoodD (n := 1) (κ, σ, p4) ↔ (E14 κ σ).isSome := by decide +kernel
theorem c14b : ∀ κ σ i, E14 κ σ = some i → ∃ p, gMap p (κ, σ, p4) = (![.phi], 0, p4) := by decide +kernel
theorem c14c : ∀ i, (Finset.univ.filter fun q : (Fin 1 → VKind) × (Fin 4 → Fin 1) => E14 q.1 q.2 = some i).card = 1 := by
  decide +kernel
theorem c16 : ∀ κ σ, ¬ GoodD (n := 1) (κ, σ, p6) := by decide +kernel
theorem c20 : ∀ κ σ, ¬ GoodD (n := 2) (m := 0) (κ, σ, id) := by decide +kernel
theorem c22a : ∀ κ σ, GoodD (n := 2) (κ, σ, p2) ↔ (E22 κ σ).isSome := by decide +kernel
theorem c22b : ∀ κ σ i, E22 κ σ = some i → ∃ p, gMap p (κ, σ, p2) = (![i.1, i.2], ![0, 1], p2) := by decide +kernel
theorem c22c : ∀ i, (Finset.univ.filter fun q : (Fin 2 → VKind) × (Fin 2 → Fin 2) => E22 q.1 q.2 = some i).card =
    if X3 i.1 && X3 i.2 then 2 else 0 := by decide +kernel
theorem c24a : ∀ κ σ, GoodD (n := 2) (κ, σ, p4) ↔ (E24 κ σ).isSome := by decide +kernel
theorem c24b : ∀ κ σ i, E24 κ σ = some i → ∃ p, gMap p (κ, σ, p4) = (![.phi, i], ![0, 0, 0, 1], p4) := by decide +kernel
theorem c24c : ∀ i, (Finset.univ.filter fun q : (Fin 2 → VKind) × (Fin 4 → Fin 2) => E24 q.1 q.2 = some i).card =
    if X3 i then 8 else 0 := by decide +kernel
theorem c26a : ∀ κ σ, GoodD (n := 2) (κ, σ, p6) ↔ (E26 κ σ).isSome := by decide +kernel
theorem c26c : ∀ i, (Finset.univ.filter fun q : (Fin 2 → VKind) × (Fin 6 → Fin 2) => E26 q.1 q.2 = some i).card =
    if i then 8 else 12 := by decide +kernel

end YMFlow.M3.Proofs.Graphs
