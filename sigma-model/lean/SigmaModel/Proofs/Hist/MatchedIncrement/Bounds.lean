module

public import SigmaModel.Proofs.Hist.MatchedIncrement.Step

/-!
# The two sides of the matching threshold for `HistoryMatchedIncrement` (P2:L2182–2192)

The logarithm of each history sum is split into the terms of the sites near the changed
set and the terms of the other sites. Below the threshold the coverage bound alone
controls each grid. Above it the near terms are compared between the grids.
-/

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedIncrement

@[expose] public section

/-- The constant in the bound of the exponents. -/
noncomputable def epsConst (C α : ℝ) : ℝ := 2 * C * (16 / α) ^ 2 * Real.exp α

/-- The smallest threshold constant used above the threshold. -/
noncomputable def thConst (C α : ℝ) (P sStar : ℕ) : ℝ :=
  sStar + 4 * (P + 1) / α + 32 * epsConst C α / α + 16

noncomputable def shortConst (K κ : ℝ) : ℝ := 2 * (4 * K + 2 * K * Real.exp κ * (8 / κ) ^ 2)

noncomputable def longConst (K κ α C : ℝ) : ℝ :=
  8 * K * (Real.exp κ + 2 * epsConst C α) * (2 * (2 / (min κ α / 8)) ^ 2 *
    Real.exp (min κ α / 8)) + 4 * K * Real.exp κ * (8 / κ) ^ 2 * Real.exp κ

theorem epsConst_nonneg {C α : ℝ} (hC : 0 ≤ C) : 0 ≤ epsConst C α := by
  unfold epsConst
  positivity

theorem thConst_pos {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (P sStar : ℕ) :
    0 < thConst C α P sStar := by
  have := epsConst_nonneg (α := α) hC
  unfold thConst
  positivity

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {K c κ : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
/-- The logarithm is the sum over any list containing every site. -/
theorem log_Z_sum (h : Rare d K c κ) {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath) {r : State X Y n} (hr : r ∈ d.chart)
    {E : Set d.Word} (L M : List (Site R R)) (hL : ∀ x, x ∈ L ++ M) :
    Real.log (d.Z E r) = logSum d r E L + logSum d r (excl d E L) M := by
  have h1 := Z_excl_all h.facts (fun g hg => sites_nonempty d hp hg) hr E (L ++ M) hL
  rw [log_Z_eq (d := d) r E (L ++ M), h1, Real.log_one, add_zero, logSum_append]

omit [DecidableEq X] [DecidableEq Y] in
/-- One grid below the matching threshold (P2:L2182–2187). -/
theorem short_bound (h : Rare d K c κ) (hK : 0 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hp : RuleProperties d C P c₀ cPath)
    {r₀ r₁ : State X Y n} (hr₀ : r₀ ∈ d.chart) (hr₁ : r₁ ∈ d.chart)
    {A : Finset (Site R R)} (hA : A.Nonempty) (hag : d.Agree (Finset.univ \ A) r₀ r₁)
    {E : Set d.Word} (hE : MeasurableSet E) :
    |Real.log (d.Z E r₁) - Real.log (d.Z E r₀)| ≤
      (4 * K + 2 * K * Real.exp κ * (8 / κ) ^ 2) * A.card * Real.exp (-c * d.b) := by
  set L := (Compact.neighbourhood A 0).toList with hLdef
  set M := (Finset.univ \ Compact.neighbourhood A 0).toList with hMdef
  have hall : ∀ x, x ∈ L ++ M := by
    intro x
    simp only [hLdef, hMdef, List.mem_append, Finset.mem_toList, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    exact em _
  have hag' : d.Agree (Finset.univ \ A) r₁ r₀ := fun z hz => (hag z hz).symm
  have hnear := h.logSum_crude hr₁ hr₀ hE L
  have hfar := h.logSum_far hK hκ hκ1 hr₁ hr₀ hA hag' 0 (L := M) (Finset.nodup_toList _)
    (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2)
    (measurableSet_excl (d := d) hE L)
  rw [Nat.cast_zero, mul_zero, zero_div, sub_zero] at hfar
  have hlen : (L.length : ℝ) ≤ A.card := by
    have h0 := card_nbhd_le A 0
    rw [hLdef, Finset.length_toList]
    exact_mod_cast h0.trans (by simp)
  have hq : 0 ≤ 4 * (K * Real.exp (-c * d.b)) := by positivity
  rw [log_Z_sum h hp hr₁ L M hall, log_Z_sum h hp hr₀ L M hall, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add
    (hnear.trans (mul_le_mul_of_nonneg_right hlen hq)) hfar).trans_eq ?_)
  ring

variable {X' Y' J' : Type} [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y']
  [Fintype J'] [LinearOrder J'] {R' : ℕ} [NeZero R'] {d' : StepData X' Y' (Site R' R') J' n}
  {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ} {m : Compact.Match A A' l}
  {p : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m}
  {C : ℝ} {P sStar : ℕ} {c₀ cPath α : ℝ}

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The two grids above the matching threshold (P2:L2187–2191). -/
theorem split_bound (H : Matched d d' p C P c₀ cPath α sStar K c κ) (hK : 0 ≤ K)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {t s h q : ℕ} (Ra : Radii d d' l t s h q sStar)
    (e : RetainedMatch d d' p (Compact.neighbourhood A q) (Compact.neighbourhood A' q))
    {E : Set d.Word} {E' : Set d'.Word} (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hex : e.exclusions d d' p E E') (hA : A.Nonempty)
    {r₀ r₁ : State X Y n} {r₀' r₁' : State X' Y' n} (hr₀ : r₀ ∈ d.chart)
    (hr₁ : r₁ ∈ d.chart) (hr₀' : r₀' ∈ d'.chart) (hr₁' : r₁' ∈ d'.chart)
    (hag : d.Agree (Finset.univ \ A) r₀ r₁) (hag' : d'.Agree (Finset.univ \ A') r₀' r₁')
    (h₀ : p.agree r₀ r₀') (h₁ : p.agree r₁ r₁') {ε : ℝ}
    (hε : d.b * (C * d.b ^ P * (2 * s + 1 : ℕ) ^ 2 * Real.exp (-α * h)) ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    |(Real.log (d.Z E r₁) - Real.log (d.Z E r₀)) -
      (Real.log (d'.Z E' r₁') - Real.log (d'.Z E' r₀'))| ≤
      A.card * (2 * t + 1 : ℕ) ^ 2 *
          (8 * (K * Real.exp (-c * d.b)) * (Real.exp (-κ * s) + 2 * ε)) +
        2 * (2 * K * Real.exp κ * (8 / κ) ^ 2 * A.card * Real.exp (-c * d.b - κ * t / 2)) := by
  have htl : t ≤ l := by
    have := Ra.step
    omega
  set L := (Compact.neighbourhood A t).toList with hLdef
  set M := (Finset.univ \ Compact.neighbourhood A t).toList with hMdef
  set L' := L.map (siteMap m) with hL'def
  set M' := (Finset.univ \ Compact.neighbourhood A' t).toList with hM'def
  have hall : ∀ x, x ∈ L ++ M := by
    intro x
    simp only [hLdef, hMdef, List.mem_append, Finset.mem_toList, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    exact em _
  have hmemL' : ∀ x, x ∈ L' ↔ x ∈ Compact.neighbourhood A' t := by
    intro x
    rw [← image_nbhd m htl]
    simp only [hL'def, hLdef, List.mem_map, Finset.mem_toList, Finset.mem_image]
  have hall' : ∀ x, x ∈ L' ++ M' := by
    intro x
    rw [List.mem_append, hmemL', hM'def, Finset.mem_toList, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and]
    exact em _
  have hnear := logSum_matched H Ra e hr₀ hr₁ hr₀' hr₁' h₀ h₁ hε hε0 hε1 L
    (fun x hx => Finset.mem_toList.mp hx) E E' hE hE' (fun g => hex g)
  rw [← hL'def] at hnear
  have hfar := H.rare.logSum_far hK hκ hκ1 hr₁ hr₀ hA (fun z hz => (hag z hz).symm) t
    (L := M) (Finset.nodup_toList _)
    (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2)
    (measurableSet_excl (d := d) hE L)
  have hA' : A'.Nonempty := by
    rw [← Finset.card_pos, card_changed m]
    exact hA.card_pos
  have hfar' := H.rare'.logSum_far hK hκ hκ1 hr₁' hr₀' hA' (fun z hz => (hag' z hz).symm) t
    (L := M') (Finset.nodup_toList _)
    (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2)
    (measurableSet_excl (d := d') hE' L')
  rw [card_changed m, H.strength] at hfar'
  have hlen : (L.length : ℝ) ≤ A.card * (2 * t + 1 : ℕ) ^ 2 := by
    rw [hLdef, Finset.length_toList]
    exact_mod_cast card_nbhd_le A t
  have hq : 0 ≤ 8 * (K * Real.exp (-c * d.b)) * (Real.exp (-κ * s) + 2 * ε) :=
    mul_nonneg (by positivity) (add_nonneg (Real.exp_pos _).le (by linarith))
  have hnear' := hnear.trans (mul_le_mul_of_nonneg_right hlen hq)
  rw [log_Z_sum H.rare H.props hr₁ L M hall, log_Z_sum H.rare H.props hr₀ L M hall,
    log_Z_sum H.rare' H.props' hr₁' L' M' hall', log_Z_sum H.rare' H.props' hr₀' L' M' hall']
  rw [abs_le] at hnear' hfar hfar' ⊢
  constructor <;> linarith [hnear'.1, hnear'.2, hfar.1, hfar.2, hfar'.1, hfar'.2]

/-- The exponent bound above the threshold. -/
theorem epsilon_le {α b C : ℝ} {P l s h : ℕ} (hα : 0 < α) (hC : 0 ≤ C) (hb : 1 ≤ b)
    (hs : 2 * s + 1 ≤ l + 1) (hh : (l : ℝ) - 1 ≤ 2 * h)
    (hlog : (P + 1) * Real.log b ≤ α * l / 4) :
    b * (C * b ^ P * (2 * s + 1 : ℕ) ^ 2 * Real.exp (-α * h)) ≤
      epsConst C α * Real.exp (-α * l / 8) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hpow : b ^ (P + 1) ≤ Real.exp (α * l / 4) := by
    have h1 : b ^ (P + 1) = Real.exp ((P + 1 : ℕ) * Real.log b) := by
      rw [Real.exp_nat_mul, Real.exp_log hb0]
    rw [h1, Real.exp_le_exp]
    exact_mod_cast hlog
  have hsq : ((2 * s + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * (16 / α) ^ 2 * Real.exp (α * (l + 1) / 16) := by
    have h0 : ((2 * s + 1 : ℕ) : ℝ) ≤ l + 1 := by exact_mod_cast hs
    set u := α * ((l : ℝ) + 1) / 16 with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 := Real.quadratic_le_exp_of_nonneg hu0
    have h2 : (l : ℝ) + 1 = 16 / α * u := by
      rw [hu]
      field_simp
    calc ((2 * s + 1 : ℕ) : ℝ) ^ 2 ≤ (16 / α * u) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (h2 ▸ h0) 2
      _ = (16 / α) ^ 2 * u ^ 2 := mul_pow _ _ _
      _ ≤ (16 / α) ^ 2 * (2 * Real.exp u) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 2 * (16 / α) ^ 2 * Real.exp u := by ring
  have he : Real.exp (α * l / 4) * Real.exp (α * (l + 1) / 16) * Real.exp (-α * h) ≤
      Real.exp α * Real.exp (-α * l / 8) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hh hα.le
    have h2 : (0 : ℝ) ≤ α * l := by positivity
    nlinarith
  calc b * (C * b ^ P * (2 * s + 1 : ℕ) ^ 2 * Real.exp (-α * h))
      = C * b ^ (P + 1) * (2 * s + 1 : ℕ) ^ 2 * Real.exp (-α * h) := by ring
    _ ≤ C * Real.exp (α * l / 4) * (2 * (16 / α) ^ 2 * Real.exp (α * (l + 1) / 16)) *
          Real.exp (-α * h) := by
        gcongr
    _ = 2 * C * (16 / α) ^ 2 *
          (Real.exp (α * l / 4) * Real.exp (α * (l + 1) / 16) * Real.exp (-α * h)) := by
        ring
    _ ≤ 2 * C * (16 / α) ^ 2 * (Real.exp α * Real.exp (-α * l / 8)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = epsConst C α * Real.exp (-α * l / 8) := by
        unfold epsConst
        ring

/-- The numerical bound above the threshold, with rate `min κ α / 16`. -/
theorem long_numbers {K c κ α b Cε : ℝ} {l t s : ℕ} {a : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (hα : 0 < α) (hCε : 0 ≤ Cε) (ha : 0 ≤ a) (ht : 2 * t + 1 ≤ l + 1)
    (hs : (l : ℝ) / 8 - 1 ≤ s) (htl : (l : ℝ) / 8 - 1 ≤ t) :
    a * (2 * t + 1 : ℕ) ^ 2 * (8 * (K * Real.exp (-c * b)) *
          (Real.exp (-κ * s) + 2 * (Cε * Real.exp (-α * l / 8)))) +
        2 * (2 * K * Real.exp κ * (8 / κ) ^ 2 * a * Real.exp (-c * b - κ * t / 2)) ≤
      (8 * K * (Real.exp κ + 2 * Cε) * (2 * (2 / (min κ α / 8)) ^ 2 *
            Real.exp (min κ α / 8)) +
          4 * K * Real.exp κ * (8 / κ) ^ 2 * Real.exp κ) * a *
        Real.exp (-c * b - min κ α / 16 * l) := by
  set lam := min κ α / 8 with hlam
  have hlam0 : 0 < lam := div_pos (lt_min hκ hα) (by norm_num)
  have hlκ : lam ≤ κ / 8 := by
    rw [hlam]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hlα : lam ≤ α / 8 := by
    rw [hlam]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hv : min κ α / 16 = lam / 2 := by
    rw [hlam]
    ring
  rw [hv]
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hdec : Real.exp (-κ * s) + 2 * (Cε * Real.exp (-α * l / 8)) ≤
      (Real.exp κ + 2 * Cε) * Real.exp (-lam * l) := by
    have h1 : Real.exp (-κ * s) ≤ Real.exp κ * Real.exp (-lam * l) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h2 := mul_le_mul_of_nonneg_left hs hκ.le
      have h3 := mul_le_mul_of_nonneg_right hlκ hl
      nlinarith
    have h4 : Real.exp (-α * l / 8) ≤ Real.exp (-lam * l) := by
      rw [Real.exp_le_exp]
      have h3 := mul_le_mul_of_nonneg_right hlα hl
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 hCε
    nlinarith
  have hsq : ((2 * t + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * (2 / lam) ^ 2 * Real.exp lam * Real.exp (lam * l / 2) := by
    have h0 : ((2 * t + 1 : ℕ) : ℝ) ≤ l + 1 := by exact_mod_cast ht
    set u := lam * ((l : ℝ) + 1) / 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 := Real.quadratic_le_exp_of_nonneg hu0
    have h2 : (l : ℝ) + 1 = 2 / lam * u := by
      rw [hu]
      field_simp
    have h3 : Real.exp u ≤ Real.exp lam * Real.exp (lam * l / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp, hu]
      nlinarith
    calc ((2 * t + 1 : ℕ) : ℝ) ^ 2 ≤ (2 / lam * u) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (h2 ▸ h0) 2
      _ = (2 / lam) ^ 2 * u ^ 2 := mul_pow _ _ _
      _ ≤ (2 / lam) ^ 2 * (2 * (Real.exp lam * Real.exp (lam * l / 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 2 * (2 / lam) ^ 2 * Real.exp lam * Real.exp (lam * l / 2) := by ring
  have hfar : Real.exp (-c * b - κ * t / 2) ≤
      Real.exp κ * Real.exp (-c * b - lam / 2 * l) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 := mul_le_mul_of_nonneg_left htl hκ.le
    have h3 := mul_le_mul_of_nonneg_right hlκ hl
    nlinarith
  have hcomb : Real.exp (lam * l / 2) * (Real.exp (-c * b) * Real.exp (-lam * l)) =
      Real.exp (-c * b - lam / 2 * l) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have h1 : a * (2 * t + 1 : ℕ) ^ 2 * (8 * (K * Real.exp (-c * b)) *
        (Real.exp (-κ * s) + 2 * (Cε * Real.exp (-α * l / 8)))) ≤
      8 * K * (Real.exp κ + 2 * Cε) * (2 * (2 / lam) ^ 2 * Real.exp lam) * a *
        Real.exp (-c * b - lam / 2 * l) := by
    rw [← hcomb]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hsq ha)
      (mul_le_mul_of_nonneg_left hdec (by positivity)) ?_ (by positivity)).trans_eq (by ring)
    exact mul_nonneg (by positivity) (add_nonneg (Real.exp_pos _).le (by positivity))
  have h2 : 2 * (2 * K * Real.exp κ * (8 / κ) ^ 2 * a * Real.exp (-c * b - κ * t / 2)) ≤
      4 * K * Real.exp κ * (8 / κ) ^ 2 * Real.exp κ * a *
        Real.exp (-c * b - lam / 2 * l) := by
    have h3 : 0 ≤ 4 * K * Real.exp κ * (8 / κ) ^ 2 * a := by positivity
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hfar h3).trans_eq (by ring))
  refine (add_le_add h1 h2).trans_eq ?_
  ring

/-- Above the threshold the logarithm of the strength is small against `l`, and the bound of
the exponents is at most one quarter. -/
theorem threshold_facts {α b C : ℝ} {P sStar l : ℕ} (hC : 0 ≤ C) (hα : 0 < α) (hb : 1 ≤ b)
    (hl : (sStar : ℝ) + thConst C α P sStar * (1 + Real.log b) ≤ l) :
    (P + 1) * Real.log b ≤ α * l / 4 ∧ epsConst C α * Real.exp (-α * l / 8) ≤ 1 / 4 ∧
      2 * sStar ≤ l := by
  have hlog0 : 0 ≤ Real.log b := Real.log_nonneg hb
  have hth := thConst_pos hC hα P sStar
  have hsS : (0 : ℝ) ≤ sStar := Nat.cast_nonneg _
  have hE := epsConst_nonneg (α := α) hC
  have hP1 : (0 : ℝ) ≤ 4 * (P + 1) / α := by positivity
  have hP2 : (0 : ℝ) ≤ 32 * epsConst C α / α := by positivity
  have hmul := mul_nonneg hth.le hlog0
  have hBl : thConst C α P sStar ≤ l := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * (P + 1) / α ≤ thConst C α P sStar := by
      unfold thConst
      linarith
    have h2 : 4 * (P + 1) / α * Real.log b ≤ l := by
      refine (mul_le_mul_of_nonneg_right h1 hlog0).trans (le_trans ?_ hl)
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hα.le
    have h4 : α * (4 * (P + 1) / α * Real.log b) = 4 * ((P + 1) * Real.log b) := by
      field_simp
    linarith
  · have h1 : 32 * epsConst C α / α ≤ l := by
      refine le_trans ?_ hBl
      unfold thConst
      linarith
    have h2 : 4 * epsConst C α ≤ α * l / 8 := by
      have := (div_le_iff₀ hα).mp h1
      linarith
    have h3 : α * l / 8 ≤ Real.exp (α * l / 8) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  · have h1 : (sStar : ℝ) ≤ thConst C α P sStar := by
      unfold thConst
      linarith
    have : 2 * (sStar : ℝ) ≤ l := by nlinarith
    exact_mod_cast this

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
/-- The bound above the threshold. -/
theorem long_bound (H : Matched d d' p C P c₀ cPath α sStar K c κ) (hK : 0 ≤ K)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hα : 0 < α) (hC : 0 ≤ C) (hb : 1 ≤ d.b)
    (Ra : Radii d d' l (l / 8) (l / 8) (l / 2) (l / 4) sStar)
    (e : RetainedMatch d d' p (Compact.neighbourhood A (l / 4))
      (Compact.neighbourhood A' (l / 4)))
    {E : Set d.Word} {E' : Set d'.Word} (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hex : e.exclusions d d' p E E') (hA : A.Nonempty)
    {r₀ r₁ : State X Y n} {r₀' r₁' : State X' Y' n} (hr₀ : r₀ ∈ d.chart)
    (hr₁ : r₁ ∈ d.chart) (hr₀' : r₀' ∈ d'.chart) (hr₁' : r₁' ∈ d'.chart)
    (hag : d.Agree (Finset.univ \ A) r₀ r₁) (hag' : d'.Agree (Finset.univ \ A') r₀' r₁')
    (h₀ : p.agree r₀ r₀') (h₁ : p.agree r₁ r₁')
    (hl : (sStar : ℝ) + thConst C α P sStar * (1 + Real.log d.b) ≤ l) :
    |(Real.log (d.Z E r₁) - Real.log (d.Z E r₀)) -
      (Real.log (d'.Z E' r₁') - Real.log (d'.Z E' r₀'))| ≤
      longConst K κ α C * A.card * Real.exp (-c * d.b - min κ α / 16 * l) := by
  obtain ⟨hlogP, hsmall, _⟩ := threshold_facts hC hα hb hl
  have hε := epsilon_le (b := d.b) (C := C) (P := P) (l := l) (s := l / 8) (h := l / 2) hα hC
    hb (by omega) (by
      have h1 : l ≤ 2 * (l / 2) + 1 := by omega
      have h2 : (l : ℝ) ≤ 2 * (l / 2 : ℕ) + 1 := by exact_mod_cast h1
      linarith) hlogP
  have hε0 : 0 ≤ epsConst C α * Real.exp (-α * l / 8) :=
    mul_nonneg (epsConst_nonneg hC) (Real.exp_pos _).le
  refine (split_bound H hK hκ hκ1 Ra e hE hE' hex hA hr₀ hr₁ hr₀' hr₁' hag hag' h₀ h₁ hε
    hε0 hsmall).trans ?_
  have hl8 : (l : ℝ) / 8 - 1 ≤ (l / 8 : ℕ) := by
    have h1 : l ≤ 8 * (l / 8) + 8 := by omega
    have h2 : (l : ℝ) ≤ 8 * (l / 8 : ℕ) + 8 := by exact_mod_cast h1
    linarith
  exact long_numbers (c := c) (b := d.b) hK hκ hα (epsConst_nonneg hC) (Nat.cast_nonneg _)
    (by omega) hl8 hl8

/-- Below a polylogarithmic threshold the rate in `l` costs half of the rate in `b`. -/
theorem short_exp {b v c B M : ℝ} {sStar l : ℕ} (hv : 0 < v) (hc : 0 < c) (hB : 0 < B)
    (hM : M = 4 * v * B / c) (hb : 1 ≤ b)
    (hbM : 4 * (v * (sStar + B) + v * B * M) / c ≤ b)
    (hl : (l : ℝ) ≤ sStar + B * (1 + Real.log b)) :
    Real.exp (-c * b) ≤ Real.exp (-(c / 2) * b - v * l) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  rw [Real.exp_le_exp]
  have hlog : Real.log b ≤ b / M + M := by
    have h3 := Real.log_le_sub_one_of_pos (div_pos hb0 hM0)
    rw [Real.log_div hb0.ne' hM0.ne'] at h3
    have h4 := Real.log_le_sub_one_of_pos hM0
    linarith
  have h5 : v * B * (b / M) = c * b / 4 := by
    rw [hM]
    field_simp
  have h6 : v * (sStar + B) + v * B * M ≤ c * b / 4 := by
    have := (div_le_iff₀ hc).mp hbM
    linarith
  have h7 := mul_le_mul_of_nonneg_left hl hv.le
  have h8 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hv.le hB.le)
  nlinarith

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype X'] [Fintype Y']
  [DecidableEq X'] [DecidableEq Y'] in
/-- The radii around a matched site. On different grids the margins of the match show that
the smaller history cap is at least `l`. -/
theorem radii_of [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype X']
    [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] (hC : 1 ≤ C)
    (hp : RuleProperties d C P c₀ cPath) (hp' : RuleProperties d' C P c₀ cPath)
    (hA : A.Nonempty) (m : Compact.Match A A' l) (hcap : m.sameGrid = true → d.cap = d'.cap)
    (hlarge : 2 * sStar ≤ l) :
    Radii d d' l (l / 8) (l / 8) (l / 2) (l / 4) sStar := by
  have hcapR : ∀ {T : ℕ} [NeZero T] (cap : ℕ), C * Fintype.card (Site T T) ≤ cap → T ≤ cap := by
    intro T _ cap h1
    rw [Fintype.card_prod, ZMod.card] at h1
    have h3 : ((T * T : ℕ) : ℝ) ≤ C * (T * T : ℕ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hC
    exact (Nat.le_mul_self T).trans (by exact_mod_cast h3.trans h1)
  have hmin : d.cap = d'.cap ∨ l ≤ min d.cap d'.cap := by
    cases hm : m.sameGrid
    · obtain ⟨a, ha⟩ := hA
      have h1 := m.margin a ha 0 (Or.inl hm)
      simp only [Matrix.cons_val_zero] at h1
      have h2 : l ≤ R := by omega
      exact Or.inr (le_min (h2.trans (hcapR _ hp.cap.1))
        ((h2.trans (m.cross hm).1).trans (hcapR _ hp'.cap.1)))
    · exact Or.inl (hcap hm)
  refine ⟨by omega, by omega, by omega, by omega, fun k hk h => ?_, fun k hk h => ?_⟩
  · rcases hmin with h1 | h1
    · rw [← h1, min_self]
      exact hk
    · by_contra hc
      exact h ⟨by omega, by omega⟩
  · rcases hmin with h1 | h1
    · rw [h1, min_self]
      exact hk
    · by_contra hc
      exact h ⟨by omega, by omega⟩

end

end SigmaModel.HistoryMatchedIncrement
