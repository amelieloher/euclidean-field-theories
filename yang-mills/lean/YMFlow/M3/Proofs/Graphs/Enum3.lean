module

public import YMFlow.M3.Proofs.Graphs.Enum2

/-!
# x.graphs, stage 6c: `𝔉₂` as the sum of seven contractions
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow Equiv

/-- The slot of the representative to which a slot `s` goes. If all lines join the two vertices, each line keeps its
place, and its end at the first vertex comes first. Otherwise the line at the first vertex comes first, then the line
which joins the two vertices, with its end at the first vertex, and then the line at the second vertex. -/
def T26 (σ : Fin 6 → Fin 2) : Bool → Fin 6 → Fin 6
  | true, s => ⟨2 * (s.1 / 2) + (σ s).1, by omega⟩
  | false, s => ⟨2 * ((σ s).1 + (σ (p6 s)).1) + if σ s = σ (p6 s) then s.1 % 2 else (σ s).1, by split <;> omega⟩

theorem c26b : ∀ κ σ i, E26 κ σ = some i → ∃ p : Perm (Fin 2) × Perm (Fin 6), gMap p (κ, σ, p6) = R26 i := by
  have h : ∀ κ σ i, E26 κ σ = some i → (∀ s, κ s = .phi) ∧ Function.Injective (T26 σ i) ∧
      (∀ s, (R26 i).2.1 (T26 σ i s) = σ s) ∧ ∀ s, p6 (T26 σ i s) = T26 σ i (p6 s) := by decide +kernel
  intro κ σ i hi
  obtain ⟨h1, h0, h2, h3⟩ := h κ σ i hi
  refine ⟨(1, Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h0)),
    (isMap_iff _ _ _).1 ⟨fun v => ?_, h2, fun s => ?_⟩⟩
  · refine Eq.trans ?_ (h1 v).symm
    cases i <;> fin_cases v <;> rfl
  · refine Eq.trans ?_ (h3 s)
    cases i <;> rfl

/-! ## The sum -/

open scoped Classical in
/-- The sum over the good encodings of one size. -/
noncomputable def Sg (F : ∀ n m : ℕ, VacGraph n m → ℝ) (n m : ℕ) : ℝ := ∑ Γ : VacGraph n m, if Good Γ then F n m Γ else 0

theorem sg_eq (F : ∀ n m : ℕ, VacGraph n m → ℝ) {n m : ℕ} (h : ∀ Γ : VacGraph n m, Good Γ ↔ GoodD Γ) :
    Sg F n m = ∑ Γ : VacGraph n m, if GoodD Γ then F n m Γ else 0 :=
  Finset.sum_congr rfl fun Γ _ => by
    by_cases q : GoodD Γ
    · rw [if_pos q, if_pos ((h Γ).2 q)]
    · rw [if_neg q, if_neg fun q' => q ((h Γ).1 q')]

theorem sg_zero (F : ∀ n m : ℕ, VacGraph n m → ℝ) {n m : ℕ} (h : ∀ Γ : VacGraph n m, ¬ Good Γ) : Sg F n m = 0 :=
  Finset.sum_eq_zero fun Γ _ => if_neg (h Γ)

theorem not_good_odd {n m : ℕ} (hm : m % 2 = 1) (Γ : VacGraph n m) : ¬ Good Γ := fun h => by
  have := h.2.2
  unfold VacGraph.order2 at this
  omega

/-- No good encoding from the check at one pairing. -/
theorem not_goodD {n m : ℕ} {f₀ : Fin m → Fin m} (h₀ : f₀ ∈ Prs m) (h : ∀ κ σ, ¬ GoodD (n := n) (κ, σ, f₀))
    (Γ : VacGraph n m) : ¬ GoodD Γ := fun q => by
  obtain ⟨κ, σ, f⟩ := Γ
  have hf : f ∈ Prs m := Finset.mem_filter.2 ⟨Finset.mem_univ _, q.1.1, q.1.2.1⟩
  obtain ⟨τ, hτ⟩ := prs_conj hf h₀
  have e : gMap (1, τ) (κ, σ, f) = (κ, fun s => σ (τ⁻¹ s), f₀) := Prod.ext rfl (Prod.ext rfl (funext fun s => by
    show τ (f (τ⁻¹ s)) = f₀ s
    rw [← hτ, prm_self_inv]))
  have := (goodD_gMap (1, τ) _).2 q
  rw [e] at this
  exact h _ _ this

theorem id_mem0 : (id : Fin 0 → Fin 0) ∈ Prs 0 := by decide
theorem card_prs0 : (Prs 0).card = 1 := by decide

theorem sum_X3 (c : ℝ) (f : VKind → ℝ) (k : ℕ) (hk : (k : ℝ) = c) :
    ∑ i, ((if X3 i then k else 0 : ℕ) : ℝ) * f i = c * ∑ i, if X3 i then f i else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [hk]

section

variable (F : ∀ n m : ℕ, VacGraph n m → ℝ)

theorem s10 (h1 : ∀ Γ p, GoodD Γ → F 1 0 (gMap p Γ) = F 1 0 Γ) : Sg F 1 0 = F 1 0 (![.w2], 0, id) := by
  have h := sum_cls (F 1 0) h1 id_mem0 (fun _ : Unit => (![.w2], 0, id)) E10 (fun _ => 1) c10a c10b c10c
  rw [card_prs0] at h
  rw [sg_eq F good_one]
  refine h.trans ?_
  simp

theorem s12 (h1 : ∀ Γ p, GoodD Γ → F 1 2 (gMap p Γ) = F 1 2 Γ) :
    Sg F 1 2 = ∑ i, if X3 i then F 1 2 (![i], 0, p2) else 0 := by
  have h := sum_cls (F 1 2) h1 p2_mem (fun i => (![i], 0, p2)) E12 (fun i => if X3 i then 1 else 0) c12a c12b c12c
  rw [card_prs2, sum_X3 1 _ 1 (by norm_num)] at h
  rw [sg_eq F good_one]
  refine h.trans ?_
  rw [Nat.cast_one, one_mul, one_mul]

theorem s14 (h1 : ∀ Γ p, GoodD Γ → F 1 4 (gMap p Γ) = F 1 4 Γ) : Sg F 1 4 = 3 * F 1 4 (![.phi], 0, p4) := by
  have h := sum_cls (F 1 4) h1 p4_mem (fun _ : Unit => (![.phi], 0, p4)) E14 (fun _ => 1) c14a c14b c14c
  rw [card_prs4] at h
  rw [sg_eq F good_one]
  refine h.trans ?_
  simp

theorem s22 (h2 : ∀ Γ p, GoodD Γ → F 2 2 (gMap p Γ) = F 2 2 Γ) :
    Sg F 2 2 = 2 * ∑ i : VKind × VKind, if X3 i.1 && X3 i.2 then F 2 2 (![i.1, i.2], ![0, 1], p2) else 0 := by
  have h := sum_cls (F 2 2) h2 p2_mem (fun i : VKind × VKind => (![i.1, i.2], ![0, 1], p2)) E22
    (fun i => if X3 i.1 && X3 i.2 then 2 else 0) c22a c22b c22c
  rw [card_prs2] at h
  rw [sg_eq F good_two]
  refine h.trans ?_
  rw [Nat.cast_one, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (X3 i.1 && X3 i.2) = q
  cases q
  · simp only [Bool.false_eq_true, if_false, Nat.cast_zero, zero_mul, mul_zero]
  · simp only [if_true, Nat.cast_ofNat]

theorem s24 (h2 : ∀ Γ p, GoodD Γ → F 2 4 (gMap p Γ) = F 2 4 Γ) :
    Sg F 2 4 = 24 * ∑ i, if X3 i then F 2 4 (![.phi, i], ![0, 0, 0, 1], p4) else 0 := by
  have h := sum_cls (F 2 4) h2 p4_mem (fun i => (![.phi, i], ![0, 0, 0, 1], p4)) E24
    (fun i => if X3 i then 8 else 0) c24a c24b c24c
  rw [card_prs4, sum_X3 8 _ 8 (by norm_num)] at h
  rw [sg_eq F good_two]
  refine h.trans ?_
  generalize (∑ i, if X3 i then F 2 4 (![.phi, i], ![0, 0, 0, 1], p4) else 0) = q
  push_cast; ring

theorem s26 (h2 : ∀ Γ p, GoodD Γ → F 2 6 (gMap p Γ) = F 2 6 Γ) :
    Sg F 2 6 = 120 * F 2 6 (R26 true) + 180 * F 2 6 (R26 false) := by
  have h := sum_cls (F 2 6) h2 p6_mem R26 E26 (fun i => if i then 8 else 12) c26a c26b c26c
  rw [card_prs6, Fintype.sum_bool] at h
  rw [sg_eq F good_two]
  refine h.trans ?_
  generalize F 2 6 (R26 true) = x
  generalize F 2 6 (R26 false) = y
  simp only [if_true, Bool.false_eq_true, if_false]
  push_cast; ring

/-- **The sum over the vacuum graphs of order `β^{-1}`.** -/
theorem sum_graphs (hF : ∀ (n m : ℕ) (Γ : VacGraph n m) p, Good Γ → F n m (gMap p Γ) = F n m Γ) :
    ∑ nm ∈ Finset.range 3 ×ˢ Finset.range 7, ((nm.1.factorial : ℝ) * nm.2.factorial)⁻¹ * ((-1) ^ (nm.1 + 1) * Sg F nm.1 nm.2) =
      F 1 0 (![.w2], 0, id) + (1 / 2) * (∑ i, if X3 i then F 1 2 (![i], 0, p2) else 0) + (1 / 8) * F 1 4 (![.phi], 0, p4) -
      (1 / 2) * (∑ i : VKind × VKind, if X3 i.1 && X3 i.2 then F 2 2 (![i.1, i.2], ![0, 1], p2) else 0) -
      (1 / 2) * (∑ i, if X3 i then F 2 4 (![.phi, i], ![0, 0, 0, 1], p4) else 0) -
      (1 / 12) * F 2 6 (R26 true) - (1 / 8) * F 2 6 (R26 false) := by
  have h1 := fun m (Γ : VacGraph 1 m) p (h : GoodD Γ) => hF 1 m Γ p ((good_one Γ).2 h)
  have h2 := fun m (Γ : VacGraph 2 m) p (h : GoodD Γ) => hF 2 m Γ p ((good_two Γ).2 h)
  have s0 : ∀ m, Sg F 0 m = 0 := fun m => sg_zero F good_zero
  have sodd : ∀ n m, m % 2 = 1 → Sg F n m = 0 := fun n m h => sg_zero F (not_good_odd h)
  have s16 : Sg F 1 6 = 0 := sg_zero F fun Γ h => not_goodD p6_mem c16 Γ ((good_one Γ).1 h)
  have s20 : Sg F 2 0 = 0 := sg_zero F fun Γ h => not_goodD id_mem0 c20 Γ ((good_two Γ).1 h)
  have e10 := s10 F (h1 0)
  have e12 := s12 F (h1 2)
  have e14 := s14 F (h1 4)
  have e22 := s22 F (h2 2)
  have e24 := s24 F (h2 4)
  have e26 := s26 F (h2 6)
  have o : ∀ n, Sg F n 1 = 0 ∧ Sg F n 3 = 0 ∧ Sg F n 5 = 0 := fun n => ⟨sodd n 1 rfl, sodd n 3 rfl, sodd n 5 rfl⟩
  clear h1 h2 hF sodd
  generalize Sg F = S at *
  generalize F 1 0 (![.w2], 0, id) = a at *
  generalize (∑ i, if X3 i then F 1 2 (![i], 0, p2) else 0) = b at *
  generalize F 1 4 (![.phi], 0, p4) = c at *
  generalize (∑ i : VKind × VKind, if X3 i.1 && X3 i.2 then F 2 2 (![i.1, i.2], ![0, 1], p2) else 0) = d at *
  generalize (∑ i, if X3 i then F 2 4 (![.phi, i], ![0, 0, 0, 1], p4) else 0) = e at *
  generalize F 2 6 (R26 true) = f at *
  generalize F 2 6 (R26 false) = g at *
  rw [Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, s0, (o _).1, (o _).2.1, (o _).2.2, e10, e12, e14, s16, s20, e22, e24,
    e26]
  have f3 : Nat.factorial 4 = 24 := rfl
  have f5 : Nat.factorial 6 = 720 := by decide
  rw [f3, f5]
  norm_num
  ring

end

section

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 W1 W2 : LocalAction N c Cj) (H : HaarChart N)
  (X : Lie N) {T : Type} (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ)

/-- **`𝔉₂` as the sum over the encodings.** -/
theorem frakF2_eq (nt : ℕ) : frakF2 K W0 W1 W2 H X tg G G0 nt =
    ∑ nm ∈ Finset.range 3 ×ˢ Finset.range 7, ((nm.1.factorial : ℝ) * nm.2.factorial)⁻¹ *
      ((-1) ^ (nm.1 + 1) * Sg (fun _ _ Γ => contraction K W0 W1 W2 H X tg G G0 Γ nt) nm.1 nm.2) := by
  unfold frakF2 Sg
  refine Finset.sum_congr rfl fun nm _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  by_cases h : Good Γ
  · rw [if_pos h]
    exact (if_pos h).trans (weight_eq Γ _ _)
  · rw [if_neg h, mul_zero, mul_zero]
    exact if_neg h

end

end YMFlow.M3.Proofs.Graphs
