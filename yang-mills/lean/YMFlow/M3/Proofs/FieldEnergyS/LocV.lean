module

public import YMFlow.M3.Proofs.FieldEnergyS.LocU

/-!
# l.fieldenergy, clause 1: products of localised families with different centres

`LocV F y E D n` is `LocU` with a loss `e^{anD}`, the cost of a centre at distance `D` (`LocU.toV`). In a product the
lengths and the losses add (`LocV.prod`), and a loss `D ≤ c₀ + c₁E` is absorbed at small rates (`LocV.toLocU`). Further:
finite sums of families over a fixed index set, one-link functions from a finite list, and the coefficients by
insertion of `Ã^{(1)}` (`LocU.insert_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical Topology
open Filter

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {Λ : Type} {F F' : Λ → Field ℤ (Lie N) → ℝ} {y : Λ → Pt ℤ} {E E' D D' : Λ → ℝ} {n : ℕ}

/-- Localised derivatives with the loss `e^{anD}`. -/
def LocV (F : Λ → Field ℤ (Lie N) → ℝ) (y : Λ → Pt ℤ) (E D : Λ → ℝ) (n : ℕ) : Prop :=
  (∀ i, SmoothSlicesAt n (F i) 0) ∧ ∃ K r a₀ : ℝ, 0 ≤ K ∧ 0 < r ∧ 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ →
    ∀ (i : Λ) (l : YMFlow.Lib.Critical.DL N), l.length ≤ n →
      |YMFlow.Lib.Taylor.dD (F i) 0 l| ≤
        K * Real.exp (-(r * E i)) * Real.exp (a * (n * D i)) * (l.map (YMFlow.Lib.Critical.wt a (y i))).prod

theorem LocU.toV (h : LocU F y E n) (y' : Λ → Pt ℤ) : LocV F y' E (fun i => (pdist (y' i) (y i) : ℝ)) n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  refine ⟨hs, K, r, a₀, hK, hr, ha₀, fun a ha haa i l hl => (hb a ha haa i l hl).trans ?_⟩
  have hl1 : 1 ≤ Real.exp (a * (pdist (y' i) (y i) : ℝ)) := Real.one_le_exp (by positivity)
  have h1 := prod_map_le_pow l (wt_nonneg a (y i)) (fun x => wt_move ha.le (y i) (y' i) x)
    (lam := Real.exp (a * (pdist (y' i) (y i) : ℝ)))
  have h2 := pow_le_pow_right₀ hl1 hl
  rw [← Real.exp_nat_mul _ n, show (n : ℝ) * (a * (pdist (y' i) (y i) : ℝ)) = a * (n * (pdist (y' i) (y i) : ℝ)) by
    ring] at h2
  rw [mul_assoc (K * _)]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))))
    (by positivity)

theorem LocV.toLocU (h : LocV F y E D n) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hE0 : ∀ i, 0 ≤ E i)
    (hD : ∀ i, D i ≤ c₀ + c₁ * E i) : LocU F y E n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  set a₁ := min a₀ (r / (2 * (n * c₁ + 1)))
  have hnc : 0 ≤ n * c₁ := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨hs, K * Real.exp (a₁ * (n * c₀)), r / 2, a₁, by positivity, half_pos hr,
    lt_min ha₀ (by positivity), fun a ha haa i l hl => (hb a ha (haa.trans (min_le_left _ _)) i l hl).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have k2 : a * (2 * (n * c₁ + 1)) ≤ r := by
    have := haa.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have k1 : a * (n * D i) ≤ a * (n * c₀) + a * (n * c₁) * E i := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD i) hn) ha.le
    linarith
  have k3 : a * (n * c₁) * E i ≤ r / 2 * E i := mul_le_mul_of_nonneg_right (by nlinarith) (hE0 i)
  have k4 : a * (n * c₀) ≤ a₁ * (n * c₀) := mul_le_mul_of_nonneg_right haa (by positivity)
  linarith

/-- The arithmetic of `LocV.mul`. -/
theorem locV_arith {p q K K' x x' z u u' : ℝ} (hpq : p ≤ q) (hp : 0 ≤ p) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hx : 0 ≤ x)
    (hx' : 0 ≤ x') (hz : x * x' ≤ z) (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    p * (K * x * u * (K' * x' * u')) ≤ q * (K * K') * z * (u * u') := by
  have hq := hp.trans hpq
  calc p * (K * x * u * (K' * x' * u')) = p * ((K * K' * (u * u')) * (x * x')) := by ring
    _ ≤ q * ((K * K' * (u * u')) * z) := mul_le_mul hpq (mul_le_mul_of_nonneg_left hz (by positivity))
        (by positivity) hq
    _ = _ := by ring

theorem LocV.mul (h : LocV F y E D n) (h' : LocV F' y E' D' n) (hE : ∀ i, 0 ≤ E i) (hE' : ∀ i, 0 ≤ E' i) :
    LocV (fun i B => F i B * F' i B) y (fun i => E i + E' i) (fun i => D i + D' i) n := by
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
  have h4 : Real.exp (a * (n * (D i + D' i))) = Real.exp (a * (n * D i)) * Real.exp (a * (n * D' i)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h4]
  exact locV_arith h2 (by positivity) hK hK' (Real.exp_pos _).le (Real.exp_pos _).le h3 (Real.exp_pos _).le
    (Real.exp_pos _).le

theorem LocV.const {f : Λ → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) (hM : 0 ≤ M) :
    LocV (N := N) (fun i _ => f i) y (fun _ => 0) (fun _ => 0) n := by
  have h := (LocU.const (N := N) (y := y) (n := n) hf hM).toV y
  have e : (fun i => (pdist (y i) (y i) : ℝ)) = fun _ => 0 := funext fun i => by
    rw [YMFlow.Lib.LatticeSym.pdist_self', Nat.cast_zero]
  rwa [e] at h

/-- Finite products. -/
theorem LocV.prod {κ : Type} (S : Finset κ) {F : κ → Λ → Field ℤ (Lie N) → ℝ} {E D : κ → Λ → ℝ}
    (hE : ∀ k i, 0 ≤ E k i) (h : ∀ k ∈ S, LocV (F k) y (E k) (D k) n) :
    LocV (fun i B => ∏ k ∈ S, F k i B) y (fun i => ∑ k ∈ S, E k i) (fun i => ∑ k ∈ S, D k i) n := by
  induction S using Finset.induction_on with
  | empty => simpa using LocV.const (N := N) (y := y) (n := n) (f := fun _ : Λ => (1 : ℝ)) (M := 1) (by simp) zero_le_one
  | insert s S hs ih =>
    have h1 := (h s (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) (hE s)
      fun i => Finset.sum_nonneg fun k _ => hE k i
    simpa only [Finset.prod_insert hs, Finset.sum_insert hs] using h1

theorem LocU.add (h : LocU F y E n) (h' : LocU F' y E n) (hE : ∀ i, 0 ≤ E i) :
    LocU (fun i B => F i B + F' i B) y E n := by
  obtain ⟨hs, K, r, a₀, hK, hr, ha₀, hb⟩ := h
  obtain ⟨hs', K', r', a₀', hK', hr', ha₀', hb'⟩ := h'
  refine ⟨fun i k es Ys => (hs i k es Ys).add (hs' i k es Ys), K + K', min r r', min a₀ a₀', by positivity,
    lt_min hr hr', lt_min ha₀ ha₀', fun a ha haa i l hl => ?_⟩
  have e : YMFlow.Lib.Taylor.dD (fun B => F i B + F' i B) 0 l =
      YMFlow.Lib.Taylor.dD (F i) 0 l + YMFlow.Lib.Taylor.dD (F' i) 0 l := by
    have := YMFlow.Lib.Critical.dirDeriv_finset_sum (Finset.univ : Finset Bool) (F := fun b => if b then F i else F' i) 0
      (fun r : Fin l.length => l[r.1].1) (fun r => l[r.1].2) (fun b _ => by
        cases b
        · exact (hs' i _ _ _).of_le (by exact_mod_cast hl)
        · exact (hs i _ _ _).of_le (by exact_mod_cast hl))
    simpa [YMFlow.Lib.Critical.dD_eq_dirDeriv] using this
  have hP := YMFlow.Lib.Critical.prod_map_nonneg l (wt_nonneg a (y i))
  have k1 : Real.exp (-(r * E i)) ≤ Real.exp (-(min r r' * E i)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (hE i)))
  have k2 : Real.exp (-(r' * E i)) ≤ Real.exp (-(min r r' * E i)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (hE i)))
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add
    ((hb a ha (haa.trans (min_le_left _ _)) i l hl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 hK) hP))
    ((hb' a ha (haa.trans (min_le_right _ _)) i l hl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 hK') hP))).trans (le_of_eq (by ring)))

theorem LocU.zero : LocU (N := N) (fun _ _ => 0) y E n := by
  refine ⟨fun _ _ _ _ => contDiffAt_const, 0, 1, 1, le_rfl, one_pos, one_pos, fun a _ _ i l _ => ?_⟩
  rw [YMFlow.Lib.Critical.dD_eq_dirDeriv, dirDeriv_of_forall_zero (fun _ => rfl)]
  simp

/-- Sums over a fixed finite set. -/
theorem LocU.fsum {κ : Type} (S : Finset κ) {F : κ → Λ → Field ℤ (Lie N) → ℝ} (hE : ∀ i, 0 ≤ E i)
    (h : ∀ k ∈ S, LocU (F k) y E n) : LocU (fun i B => ∑ k ∈ S, F k i B) y E n := by
  induction S using Finset.induction_on with
  | empty => simpa using LocU.zero (N := N) (y := y) (E := E) (n := n)
  | insert s S hs ih =>
    have h1 := (h s (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) hE
    simpa only [Finset.sum_insert hs] using h1

/-- The bound of a function of one link along a list. -/
theorem abs_dD_link_le {Hf : Lie N → ℝ} (hH : ContDiffAt ℝ n Hf 0) (e : Link ℤ) (a : ℝ) (l : YMFlow.Lib.Critical.DL N)
    (hl : l.length ≤ n) : |YMFlow.Lib.Taylor.dD (fun B : Field ℤ (Lie N) => Hf (B e)) 0 l| ≤
      (∑ m ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ m Hf 0‖) * (l.map (YMFlow.Lib.Critical.wt a e.1)).prod := by
  rw [YMFlow.Lib.Critical.dD_eq_dirDeriv]
  refine (YMFlow.Lib.Critical.abs_dirDeriv_link_le (hH.of_le (by exact_mod_cast hl)) e _ _).trans ?_
  have hP : ∏ r : Fin l.length, (if l[r.1].1 = e then ‖l[r.1].2‖ else 0) = (l.map (YMFlow.Lib.Critical.wlink e)).prod := by
    rw [← Fin.prod_univ_fun_getElem l (YMFlow.Lib.Critical.wlink e)]; rfl
  rw [hP]
  exact mul_le_mul (Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m Hf 0‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) (YMFlow.Lib.Critical.prod_map_le _ (YMFlow.Lib.Critical.wlink_nonneg _) (YMFlow.Lib.Critical.wlink_le_wt a e))
    (YMFlow.Lib.Critical.prod_map_nonneg _ (YMFlow.Lib.Critical.wlink_nonneg _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Functions of one link from a finite list. -/
theorem LocU.link {ι : Type} [Fintype ι] {Hf : ι → Lie N → ℝ} (hH : ∀ s, ContDiffAt ℝ n (Hf s) 0) (g : Λ → ι)
    (e : Λ → Link ℤ) : LocU (fun i B => Hf (g i) (B (e i))) (fun i => (e i).1) (fun _ => 0) n := by
  set M : ι → ℝ := fun s => ∑ m ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ m (Hf s) 0‖
  have hM0 : ∀ s, 0 ≤ M s := fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨fun i => (YMFlow.Lib.Critical.locB_link (hH (g i)) (e i)).1, ∑ s, M s,
    1, 1, Finset.sum_nonneg fun s _ => hM0 s, one_pos, one_pos, fun a _ _ i l hl => ?_⟩
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
  exact (abs_dD_link_le (hH (g i)) (e i) a l hl).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := M) (fun s _ => hM0 s) (Finset.mem_univ (g i))) (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _)))

/-- **The coefficients by insertion of `Ã^{(1)}`** of a uniformly localised family. -/
theorem LocU.insert_le {b : ℕ} (hb : 0 < b) (X : Lie N) (hX : ‖X‖ = 1) {k : ℕ} {f : Λ → Field ℤ (SU N) → ℝ}
    (h : LocU (fun i B => f i (expField B)) y E k) : ∃ Q r : ℝ, 0 ≤ Q ∧ 0 < r ∧ ∀ i,
      |insertCoef (f i) k (magTildeA1 b X)| ≤ Q * (1 + (pdist (y i) 0 : ℝ)) ^ k * Real.exp (-(r * E i)) := by
  obtain ⟨-, K, r, a, hK, hr, ha, hF⟩ := h
  set S : ℝ := YMFlow.Lib.Series.sumS 1 a * ∑ _d : Dir, (1 : ℝ)
  have hS0 : 0 ≤ S := mul_nonneg (YMFlow.Lib.Series.sumS_nonneg 1 _) (Finset.sum_nonneg fun _ _ => zero_le_one)
  refine ⟨(k.factorial : ℝ)⁻¹ * K * (3 * S) ^ k, r, by positivity, hr, fun i => ?_⟩
  refine (insertCoef_le hb X hX ha (y i) k (f i) (M := K * Real.exp (-(r * E i))) (by positivity) fun es => ?_).trans
    (le_of_eq ?_)
  · rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
    have h := hF a ha le_rfl i (List.ofFn fun r => (es r, magTildeA1 b X (es r))) (by simp)
    rw [List.map_ofFn, List.prod_ofFn] at h
    exact h
  · change _ * (_ * (3 * (1 + (pdist (y i) 0 : ℝ)) * S) ^ k) = _
    clear_value S
    rw [mul_pow, mul_pow, mul_pow]; ring

end YMFlow.M3.Proofs.FieldEnergyS
