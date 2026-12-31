module

public import YMFlow.M3.Proofs.FieldEnergyS.Clause4
public import YMFlow.M3.Proofs.FieldEnergyS.InsPi

/-!
# l.fieldenergy, clause 1: families with uniformly localised derivatives at the flat field

`LocU F y E n` is the uniform form of `LocB`: for a family `F_λ` of functions of the field, smooth along the finite
slices at the flat field, the derivatives along lists `l` of length `≤ n` are at most
`K e^{-r E_λ} Π_l e^{-a|y_λ - x|}|Y|` with constants `K`, `r > 0` which do not depend on `λ`, for every small rate `a`.
The class is closed under products (the lengths `E` add), moving the centre by at most `c₀ + c₁E`, sums over finite sets
of bounded size and restriction of the labels. For such a family the coefficients by insertion of `Ã^{(1)}` are at most
`Q(1 + |y_λ|)^k e^{-r E_λ}` (`LocU.insert_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical Topology
open Filter

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-- Uniformly localised derivatives at the flat field up to the order `n`, with centres `y` and lengths `E`. -/
def LocU {Λ : Type} (F : Λ → Field ℤ (Lie N) → ℝ) (y : Λ → Pt ℤ) (E : Λ → ℝ) (n : ℕ) : Prop :=
  (∀ i, SmoothSlicesAt n (F i) 0) ∧ ∃ K r a₀ : ℝ, 0 ≤ K ∧ 0 < r ∧ 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ →
    ∀ (i : Λ) (l : YMFlow.Lib.Critical.DL N), l.length ≤ n →
      |YMFlow.Lib.Taylor.dD (F i) 0 l| ≤ K * Real.exp (-(r * E i)) * (l.map (YMFlow.Lib.Critical.wt a (y i))).prod

section Rules

variable {Λ Λ' : Type} {F F' : Λ → Field ℤ (Lie N) → ℝ} {y : Λ → Pt ℤ} {E E' : Λ → ℝ} {n : ℕ}

theorem LocU.congr (h : LocU F y E n) (e : ∀ i B, F i B = F' i B) : LocU F' y E n :=
  (funext fun i => funext fun B => e i B : F = F') ▸ h

theorem LocU.reindex (h : LocU F y E n) (g : Λ' → Λ) : LocU (fun i => F (g i)) (fun i => y (g i)) (fun i => E (g i)) n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  exact ⟨fun i => hs (g i), K, r, a₀, hK, hr, ha₀, fun a ha haa i l hl => hb a ha haa (g i) l hl⟩

/-- Comparison of the lengths. -/
theorem LocU.length (h : LocU F y E n) {c₀ c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hE0 : ∀ i, 0 ≤ E i)
    (hE : ∀ i, E' i ≤ c₀ + c₁ * E i) : LocU F y E' n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  have hr' : 0 < r / (c₁ + 1) := by positivity
  refine ⟨hs, K * Real.exp (r / (c₁ + 1) * c₀), r / (c₁ + 1), a₀, by positivity, hr', ha₀,
    fun a ha haa i l hl => (hb a ha haa i l hl).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have h1 := mul_le_mul_of_nonneg_left (hE i) hr'.le
  have h2 : r / (c₁ + 1) * (c₁ * E i) ≤ r * E i := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hr.le (hE0 i)]
  nlinarith

/-- The centre may move by at most `c₀ + c₁E`. -/
theorem LocU.move (h : LocU F y E n) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hE0 : ∀ i, 0 ≤ E i) {y' : Λ → Pt ℤ}
    (hy : ∀ i, (pdist (y' i) (y i) : ℝ) ≤ c₀ + c₁ * E i) : LocU F y' E n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  set a₁ := min a₀ (r / (2 * (n * c₁ + 1)))
  have hnc : 0 ≤ n * c₁ := by positivity
  refine ⟨hs, K * Real.exp (n * (a₁ * c₀)), r / 2, a₁, by positivity, half_pos hr,
    lt_min ha₀ (by positivity), fun a ha haa i l hl => (hb a ha (haa.trans (min_le_left _ _)) i l hl).trans ?_⟩
  set D : ℝ := (pdist (y' i) (y i) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  set lam := Real.exp (a * D)
  have hl1 : 1 ≤ lam := Real.one_le_exp (by positivity)
  have h1 := prod_map_le_pow l (wt_nonneg a (y i)) (fun x => wt_move ha.le (y i) (y' i) x) (lam := lam)
  have h2 : lam ^ l.length ≤ lam ^ n := pow_le_pow_right₀ hl1 hl
  have hP := YMFlow.Lib.Critical.prod_map_nonneg l (wt_nonneg a (y' i))
  have h3 : lam ^ n ≤ Real.exp (n * (a₁ * c₀)) * Real.exp (r / 2 * E i) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have k1 : a * D ≤ a₁ * c₀ + a * (c₁ * E i) := by
      have := mul_le_mul_of_nonneg_left (hy i) ha.le
      nlinarith [mul_le_mul_of_nonneg_right haa hc₀]
    have k2 : a * (2 * (n * c₁ + 1)) ≤ r := by
      have := haa.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have k3 : n * (a * (c₁ * E i)) ≤ r / 2 * E i := by
      have : a * (n * c₁) ≤ r / 2 := by nlinarith
      calc n * (a * (c₁ * E i)) = a * (n * c₁) * E i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (hE0 i)
    nlinarith [mul_le_mul_of_nonneg_left k1 hn]
  calc K * Real.exp (-(r * E i)) * (l.map (YMFlow.Lib.Critical.wt a (y i))).prod
      ≤ K * Real.exp (-(r * E i)) * (lam ^ l.length * (l.map (YMFlow.Lib.Critical.wt a (y' i))).prod) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ K * Real.exp (-(r * E i)) * (lam ^ n * (l.map (YMFlow.Lib.Critical.wt a (y' i))).prod) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hP) (by positivity)
    _ ≤ K * Real.exp (-(r * E i)) * ((Real.exp (n * (a₁ * c₀)) * Real.exp (r / 2 * E i)) *
          (l.map (YMFlow.Lib.Critical.wt a (y' i))).prod) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hP) (by positivity)
    _ = K * Real.exp (n * (a₁ * c₀)) * (Real.exp (-(r * E i)) * Real.exp (r / 2 * E i)) *
          (l.map (YMFlow.Lib.Critical.wt a (y' i))).prod := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem LocU.mul (h : LocU F y E n) (h' : LocU F' y E' n) (hE : ∀ i, 0 ≤ E i) (hE' : ∀ i, 0 ≤ E' i) :
    LocU (fun i B => F i B * F' i B) y (fun i => E i + E' i) n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  obtain ⟨hs', K', r', a₀', hK', hr', ha₀', hb'⟩ := h'
  refine ⟨fun i k es Ys => (hs i k es Ys).mul (hs' i k es Ys), 2 ^ n * (K * K'), min r r', min a₀ a₀',
    by positivity, lt_min hr hr', lt_min ha₀ ha₀', fun a ha haa i l hl => ?_⟩
  have hm := dD_mul_le (n := l.length) (lam := 1) (w := YMFlow.Lib.Critical.wt a (y i))
    (fun l' hl' => hb a ha (haa.trans (min_le_left _ _)) i l' (hl'.trans hl))
    (fun l' hl' => hb' a ha (haa.trans (min_le_right _ _)) i l' (hl'.trans hl)) (wt_nonneg a _) (wt_nonneg a _)
    (fun _ => le_rfl) (fun x => by rw [one_mul]) le_rfl (by positivity) (by positivity) l rfl
    (smL_of _ _ (fun k es Ys => (hs i k es Ys).of_le (by exact_mod_cast hl)) l)
    (smL_of _ _ (fun k es Ys => (hs' i k es Ys).of_le (by exact_mod_cast hl)) l)
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _)))
  rw [one_pow, mul_one]
  have h2 : (2 : ℝ) ^ l.length ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hl
  have h3 : Real.exp (-(r * E i)) * Real.exp (-(r' * E' i)) ≤ Real.exp (-(min r r' * (E i + E' i))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left r r') (hE i),
      mul_le_mul_of_nonneg_right (min_le_right r r') (hE' i)]
  calc 2 ^ l.length * (K * Real.exp (-(r * E i)) * (K' * Real.exp (-(r' * E' i))))
      = 2 ^ l.length * ((K * K') * (Real.exp (-(r * E i)) * Real.exp (-(r' * E' i)))) := by ring
    _ ≤ 2 ^ n * ((K * K') * Real.exp (-(min r r' * (E i + E' i)))) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- A constant with a bound and the length `0`. -/
theorem LocU.const {f : Λ → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) (hM : 0 ≤ M) : LocU (N := N) (fun i _ => f i) y (fun _ => 0) n := by
  refine ⟨fun _ _ _ _ => contDiffAt_const, M, 1, 1, hM, one_pos, one_pos, fun a _ _ i l _ => ?_⟩
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, YMFlow.Lib.Critical.dD_eq_dirDeriv]
  unfold dirDeriv
  rcases Nat.eq_zero_or_pos l.length with h | h
  · rw [List.length_eq_zero_iff] at h
    subst h
    simpa using hf i
  · rw [iteratedFDeriv_const_of_ne h.ne']
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg hM (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))

/-- Sums over finite sets of bounded size. -/
theorem LocU.sum {ι : Type} {S : Λ → Finset ι} {M : ℕ} (hM : ∀ i, (S i).card ≤ M) {F : Λ → ι → Field ℤ (Lie N) → ℝ}
    (h : LocU (fun p : {p : Λ × ι // p.2 ∈ S p.1} => F p.1.1 p.1.2) (fun p => y p.1.1) (fun p => E p.1.1) n) :
    LocU (fun i B => ∑ s ∈ S i, F i s B) y E n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  refine ⟨fun i k es Ys => ContDiffAt.sum fun s hs' => hs ⟨(i, s), hs'⟩ k es Ys, M * K, r, a₀, by positivity, hr, ha₀,
    fun a ha haa i l hl => ?_⟩
  have e : YMFlow.Lib.Taylor.dD (fun B => ∑ s ∈ S i, F i s B) 0 l = ∑ s ∈ S i, YMFlow.Lib.Taylor.dD (F i s) 0 l := by
    simp only [YMFlow.Lib.Critical.dD_eq_dirDeriv]
    exact YMFlow.Lib.Critical.dirDeriv_finset_sum (S i) 0 _ _ fun s hs' => (hs ⟨(i, s), hs'⟩ _ _ _).of_le (by exact_mod_cast hl)
  rw [e]
  have hP := YMFlow.Lib.Critical.prod_map_nonneg l (wt_nonneg a (y i))
  have hterm : ∀ s ∈ S i, |YMFlow.Lib.Taylor.dD (F i s) 0 l| ≤
      K * Real.exp (-(r * E i)) * (l.map (YMFlow.Lib.Critical.wt a (y i))).prod := fun s hs' => hb a ha haa ⟨(i, s), hs'⟩ l hl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul, mul_assoc (M : ℝ) K, mul_assoc (M : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM i) (by positivity)

/-- A family which vanishes off a set of labels. -/
theorem LocU.of_subtype {P : Λ → Prop} (h : LocU (fun p : {i // P i} => F p.1) (fun p => y p.1) (fun p => E p.1) n)
    (h0 : ∀ i, ¬ P i → ∀ B, F i B = 0) : LocU F y E n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  refine ⟨fun i => ?_, K, r, a₀, hK, hr, ha₀, fun a ha haa i l hl => ?_⟩
  · by_cases hi : P i
    · exact hs ⟨i, hi⟩
    · rw [show F i = fun _ => 0 from funext (h0 i hi)]; exact fun _ _ _ => contDiffAt_const
  · by_cases hi : P i
    · exact hb a ha haa ⟨i, hi⟩ l hl
    · rw [YMFlow.Lib.Critical.dD_eq_dirDeriv, dirDeriv_of_forall_zero (h0 i hi), abs_zero]
      exact mul_nonneg (by positivity) (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))

/-- A factor which depends on the label and is bounded. -/
theorem LocU.smul (h : LocU F y E n) {f : Λ → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) (hM : 0 ≤ M) (hE : ∀ i, 0 ≤ E i) :
    LocU (fun i B => f i * F i B) y E n := by
  have h1 := (LocU.const (N := N) (y := y) (n := n) hf hM).mul h (fun _ => le_rfl) hE
  simpa only [zero_add] using h1

end Rules

end YMFlow.M3.Proofs.FieldEnergyS
