module

public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# x.taylorrules: exponential sums over links and tuples of links

Copied from M1 (`Scaling/Kernel.lean`: `pdist_triangle`, `pdist_comm`; `Forms/Decay.lean`: `summable_int_exp`,
`summable_pi_prod`, `summable_decay`, `natAbs_le_pdist`), not imported. The weight `wexp a e = e^{-a|e|}` and the
key bound: `e^{-c diam{x, gs}} Π_j |A_{gs j}| ≤ K Π_j wexp a (gs j)` for `A` of polynomial growth.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Distances -/

theorem pdist_triangle (x y z : Pt ℤ) : pdist x z ≤ pdist x y + pdist y z := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  simp only [CoordAbs.cabs]
  have h1 := Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  have h2 := Finset.le_sup (f := fun i => (y i - z i).natAbs) (Finset.mem_univ i)
  have : (x i - z i).natAbs ≤ (x i - y i).natAbs + (y i - z i).natAbs := by omega
  omega

theorem pdist_comm (x y : Pt ℤ) : pdist x y = pdist y x := by
  unfold pdist
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [CoordAbs.cabs]
  omega

theorem le_ptDiam {m : ℕ} (xs : Fin m → Pt ℤ) (i j : Fin m) : pdist (xs i) (xs j) ≤ ptDiam xs :=
  Finset.le_sup (f := fun st : Fin m × Fin m => pdist (xs st.1) (xs st.2)) (Finset.mem_univ (i, j))

theorem ptDiam_le {m : ℕ} (xs : Fin m → Pt ℤ) {D : ℕ} (h : ∀ i j, pdist (xs i) (xs j) ≤ D) :
    ptDiam xs ≤ D :=
  Finset.sup_le fun st _ => h st.1 st.2

theorem ptDiam_mono {m m' : ℕ} (xs : Fin m → Pt ℤ) (ys : Fin m' → Pt ℤ)
    (h : ∀ i, ∃ j, xs i = ys j) : ptDiam xs ≤ ptDiam ys :=
  ptDiam_le xs fun i j => by
    obtain ⟨i', hi⟩ := h i
    obtain ⟨j', hj⟩ := h j
    rw [hi, hj]
    exact le_ptDiam ys i' j'

theorem pdist_le_ptDiam_append {m k : ℕ} (xs : Fin m → Pt ℤ) (ys : Fin k → Pt ℤ) (i : Fin m)
    (j : Fin k) : pdist (xs i) (ys j) ≤ ptDiam (Fin.append xs ys) := by
  have := le_ptDiam (Fin.append xs ys) (Fin.castAdd k i) (Fin.natAdd m j)
  simpa using this

/-! ## Exponential sums -/

theorem summable_int_exp (a : ℝ) (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-a * |(n : ℝ)|) := by
  have hr : Real.exp (-a) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h0 : Summable fun n : ℕ => Real.exp (-a * |((n : ℤ) : ℝ)|) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).congr fun n => ?_
    rw [← Real.exp_nat_mul]
    simp [abs_of_nonneg, mul_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨h0, ?_⟩
  simpa using h0

/-- Products over tuples of a summable nonnegative function are summable. -/
theorem summable_pi_prod {α : Type} (g : α → ℝ) (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) :
    ∀ m : ℕ, Summable fun x : Fin m → α => ∏ i, g (x i)
  | 0 => by simpa using (summable_of_hasFiniteSupport (f := fun _ : Fin 0 → α => (1 : ℝ))
      (Set.toFinite _))
  | m + 1 => by
    have ih := summable_pi_prod g hg hg0 m
    have h2 := Summable.mul_of_nonneg hg ih hg0 (fun x => Finset.prod_nonneg fun i _ => hg0 _)
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).summable_iff]
    refine h2.congr fun x => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- The dependent version: products of summable nonnegative functions on the factors of a pi type. -/
theorem summable_pi_prod_dep : ∀ (m : ℕ) (β : Fin m → Type) (g : ∀ i, β i → ℝ),
    (∀ i, Summable (g i)) → (∀ i b, 0 ≤ g i b) → Summable fun x : (∀ i, β i) => ∏ i, g i (x i)
  | 0, β, g, _, _ => by
    simpa using (summable_of_hasFiniteSupport (f := fun _ : (∀ i : Fin 0, β i) => (1 : ℝ))
      (Set.toFinite _))
  | m + 1, β, g, hg, hg0 => by
    have ih := summable_pi_prod_dep m (fun i => β i.succ) (fun i => g i.succ) (fun i => hg _)
      (fun i => hg0 _)
    have h2 := Summable.mul_of_nonneg (hg 0) ih (hg0 0)
      (fun x => Finset.prod_nonneg fun i _ => hg0 _ _)
    rw [← (Fin.consEquiv β).summable_iff]
    refine h2.congr fun x => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem natAbs_le_pdist (x : Pt ℤ) (i : Dir) : ((x i).natAbs : ℝ) ≤ (pdist x 0 : ℝ) := by
  have : (x i).natAbs ≤ pdist x 0 := by
    unfold pdist
    have := Finset.le_sup (f := fun i => CoordAbs.cabs (x i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
    exact le_trans (by simp [CoordAbs.cabs]) this
  exact_mod_cast this

theorem summable_decay (c : ℝ) (hc : 0 < c) :
    Summable fun x : Pt ℤ => Real.exp (-c * (pdist x 0 : ℝ)) := by
  have h1 := summable_pi_prod (fun n : ℤ => Real.exp (-(c / 4) * |(n : ℝ)|))
    (summable_int_exp _ (by positivity)) (fun _ => (Real.exp_pos _).le) 4
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_) h1
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  have hle : ∀ i, |((x i : ℤ) : ℝ)| ≤ (pdist x 0 : ℝ) := by
    intro i
    have h2 : |((x i : ℤ) : ℝ)| = ((x i).natAbs : ℝ) := by
      rw [Nat.cast_natAbs]; simp
    rw [h2]
    exact natAbs_le_pdist x i
  have : ∑ i : Fin 4, -(c / 4) * |((x i : ℤ) : ℝ)| ≥ -c * (pdist x 0 : ℝ) := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [← Finset.mul_sum]
    push_cast at this
    nlinarith
  linarith

/-- The decaying weight of a link. -/
@[expose] def wexp (a : ℝ) (e : Link ℤ) : ℝ := Real.exp (-(a * (pdist e.1 0 : ℝ)))

theorem wexp_pos (a : ℝ) (e : Link ℤ) : 0 < wexp a e := Real.exp_pos _

theorem summable_wexp {a : ℝ} (ha : 0 < a) : Summable (wexp a) := by
  have h := summable_decay a ha
  have : Summable fun e : Link ℤ => Real.exp (-a * (pdist e.1 0 : ℝ)) :=
    (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).2
      ⟨fun x => (hasSum_fintype _).summable, by simpa using h.mul_left 4⟩
  refine this.congr fun e => ?_
  simp [wexp, neg_mul]

theorem summable_prod_wexp {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable fun gs : Fin k → Link ℤ => ∏ j, wexp a (gs j) :=
  summable_pi_prod (wexp a) (summable_wexp ha) (fun e => (wexp_pos a e).le) k

/-- `(1 + r)^q ≤ K e^{b r}`. -/
theorem one_add_pow_le_exp {b : ℝ} (hb : 0 < b) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ q ≤ K * Real.exp (b * r) := by
  refine ⟨q.factorial * Real.exp b / b ^ q, by positivity, fun r hr => ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := b * (1 + r)) (by positivity) q
  have hq : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  rw [div_le_iff₀ hq, mul_pow] at h
  have hbq : 0 < b ^ q := pow_pos hb q
  have e1 : Real.exp (b * (1 + r)) = Real.exp b * Real.exp (b * r) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hbq]
  nlinarith [h]

theorem growsPoly_const_nonneg {A : Field ℤ (Lie N)} {CA : ℝ} {q : ℕ}
    (hCA : ∀ e : Link ℤ, ‖A e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) : 0 ≤ CA := by
  have := hCA (0, 0)
  have hp : (0 : ℝ) < (1 + (pdist (0 : Pt ℤ) 0 : ℝ)) ^ q := by positivity
  by_contra hneg
  push Not at hneg
  have : CA * (1 + (pdist (0 : Pt ℤ) 0 : ℝ)) ^ q < 0 := mul_neg_of_neg_of_pos hneg hp
  linarith [norm_nonneg (A (0, 0))]

/-- `e^{-cD} ≤ Π_j e^{-2b (ρ_j - ρ_x)}` for `ρ_j ≤ D + ρ_x` and `2bk ≤ c`. -/
theorem exp_le_prod_shift {c b : ℝ} {k : ℕ} (hc : 0 < c) (hb_def : b = c / (2 * (k + 1)))
    {D ρx : ℝ} (ρ : Fin k → ℝ) (hD : ∀ j, ρ j ≤ D + ρx) (hD0 : 0 ≤ D) :
    Real.exp (-(c * D)) ≤ ∏ j : Fin k, Real.exp (-(2 * b * (ρ j - ρx))) := by
  have hb : 0 < b := by rw [hb_def]; positivity
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  have hsum : ∑ j : Fin k, 2 * b * (ρ j - ρx) ≤ k * (2 * b * D) := by
    calc ∑ j : Fin k, 2 * b * (ρ j - ρx)
        ≤ ∑ _j : Fin k, 2 * b * D := Finset.sum_le_sum fun j _ => by
          have := hD j; nlinarith
      _ = k * (2 * b * D) := by simp
  have hkb : (k : ℝ) * (2 * b) ≤ c := by
    rw [hb_def]
    have hk : (0 : ℝ) < k + 1 := by positivity
    rw [show (k : ℝ) * (2 * (c / (2 * (k + 1)))) = c * (k / (k + 1)) by field_simp]
    have : (k : ℝ) / (k + 1) ≤ 1 := by rw [div_le_one hk]; linarith
    nlinarith
  rw [Finset.sum_neg_distrib]
  nlinarith

/-- **The key bound**: decay from an anchor and polynomial growth give a product of weights. -/
theorem exp_ptDiam_prod_le {c : ℝ} (hc : 0 < c) (x : Pt ℤ) {A : Field ℤ (Lie N)}
    (hA : GrowsPoly A) (k : ℕ) : ∃ K a : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ gs : Fin k → Link ℤ,
      Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (gs i).1))) * ∏ i, ‖A (gs i)‖ ≤
        K * ∏ j, wexp a (gs j) := by
  obtain ⟨CA, q, hCA⟩ := hA
  set b := c / (2 * (k + 1)) with hb_def
  have hb : 0 < b := by positivity
  obtain ⟨Kq, hKq0, hKq⟩ := one_add_pow_le_exp hb q
  have hCA0 : 0 ≤ CA := growsPoly_const_nonneg hCA
  set ρx : ℝ := (pdist x 0 : ℝ)
  set K1 := CA * Kq * Real.exp (2 * b * ρx)
  refine ⟨K1 ^ k, b, hb, by positivity, fun gs => ?_⟩
  set D : ℝ := ((ptDiam (Fin.append ![x] fun i => (gs i).1) : ℕ) : ℝ)
  have hD : ∀ j, (pdist (gs j).1 0 : ℝ) ≤ D + ρx := by
    intro j
    have h1 := pdist_le_ptDiam_append ![x] (fun i => (gs i).1) 0 j
    have h2 := pdist_triangle (gs j).1 x 0
    rw [pdist_comm (gs j).1 x] at h2
    simp only [Matrix.cons_val_zero] at h1
    have : (pdist (gs j).1 0 : ℝ) ≤ (pdist x (gs j).1 : ℝ) + ρx := by
      simp only [ρx]; exact_mod_cast h2
    have h1' : (pdist x (gs j).1 : ℝ) ≤ D := by simp only [D]; exact_mod_cast h1
    linarith
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hexp : Real.exp (-(c * D)) ≤ ∏ j : Fin k, Real.exp (-(2 * b * ((pdist (gs j).1 0 : ℝ) - ρx))) :=
    exp_le_prod_shift hc hb_def _ hD hD0
  have hA' : ∀ j, ‖A (gs j)‖ ≤ CA * Kq * Real.exp (b * (pdist (gs j).1 0 : ℝ)) := by
    intro j
    calc ‖A (gs j)‖ ≤ CA * (1 + (pdist (gs j).1 0 : ℝ)) ^ q := hCA _
      _ ≤ CA * (Kq * Real.exp (b * (pdist (gs j).1 0 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hKq _ (Nat.cast_nonneg _)) hCA0
      _ = _ := by ring
  calc Real.exp (-(c * D)) * ∏ i, ‖A (gs i)‖
      ≤ (∏ j : Fin k, Real.exp (-(2 * b * ((pdist (gs j).1 0 : ℝ) - ρx)))) *
          ∏ j : Fin k, (CA * Kq * Real.exp (b * (pdist (gs j).1 0 : ℝ))) :=
        mul_le_mul hexp (Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hA' j)
          (Finset.prod_nonneg fun j _ => norm_nonneg _)
          (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)
    _ = ∏ j : Fin k, (K1 * wexp b (gs j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [K1, wexp]
        have : Real.exp (-(2 * b * ((pdist (gs j).1 0 : ℝ) - ρx))) *
            Real.exp (b * (pdist (gs j).1 0 : ℝ)) =
            Real.exp (2 * b * ρx) * Real.exp (-(b * (pdist (gs j).1 0 : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        calc Real.exp (-(2 * b * ((pdist (gs j).1 0 : ℝ) - ρx))) *
              (CA * Kq * Real.exp (b * (pdist (gs j).1 0 : ℝ)))
            = CA * Kq * (Real.exp (-(2 * b * ((pdist (gs j).1 0 : ℝ) - ρx))) *
              Real.exp (b * (pdist (gs j).1 0 : ℝ))) := by ring
          _ = _ := by rw [this]; ring
    _ = K1 ^ k * ∏ j, wexp b (gs j) := by
        rw [Finset.prod_mul_distrib]; simp

end YMFlow.M2.Proofs.TaylorRules
