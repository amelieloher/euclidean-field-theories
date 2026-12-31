module

public import Phi44Eps.Proofs.S7.Bounds.Operations
public import Phi44Eps.Proofs.S7.Bounds.ProfileSums
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Mathlib.Tactic.Abel

/-!
# The moments of the distance of two points under a jump and a join

Paper `paper/phi44eps.tex`, lines 2197–2211. `pairSum w i₀ k i j` is the sum of `w(x)|x_i - x_j|^k` over the configurations modulo translations. For `k = 0` it is the total mass.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

variable {ι κ : Type}

/-- The moment of order `k` of the distance of the points `i` and `j`, in lattice units. -/
@[expose] noncomputable def pairSum (w : (ι → Site) → ℝ) (i₀ : ι) (k : ℕ) (i j : ι) : ℝ≥0∞ :=
  ∑' x : Pin i₀, ENNReal.ofReal (w x.1) * ENNReal.ofReal (siteNorm (x.1 i - x.1 j) ^ k)

theorem shift_pairTerm {w : (ι → Site) → ℝ} (hw : Shift w) (k : ℕ) (i j : ι) : Shift fun x : ι → Site => ENNReal.ofReal (w x) * ENNReal.ofReal (siteNorm (x i - x j) ^ k) := by
  intro x c
  simp only [hw x c, add_sub_add_right_eq_sub]

theorem pairSum_move {w : (ι → Site) → ℝ} (hw : Shift w) (i₀ i₁ : ι) (k : ℕ) (i j : ι) : pairSum w i₀ k i j = pairSum w i₁ k i j :=
  tsum_pinMove (shift_pairTerm hw k i j) i₀ i₁

theorem pairSum_zero (w : (ι → Site) → ℝ) (i₀ i j : ι) : pairSum w i₀ 0 i j = ∑' x : Pin i₀, ENNReal.ofReal (w x.1) := by
  simp only [pairSum, pow_zero, ENNReal.ofReal_one, mul_one]

section Jump

variable [DecidableEq ι]

private theorem norm_update_le (x : ι → Site) (l i j : ι) (v : Site) :
    siteNorm (Function.update x l (x l + v) i - Function.update x l (x l + v) j) ≤ siteNorm (x i - x j) + siteNorm v := by
  have hv := siteNorm_nonneg v
  by_cases hi : i = l <;> by_cases hj : j = l
  · subst hi hj
    simp only [Function.update_self, sub_self]
    exact le_add_of_nonneg_right hv
  · subst hi
    rw [Function.update_self, Function.update_of_ne hj, add_sub_right_comm]
    exact siteNorm_add _ _
  · subst hj
    rw [Function.update_self, Function.update_of_ne hi, ← sub_sub, sub_eq_add_neg _ v]
    exact (siteNorm_add _ _).trans_eq (by rw [siteNorm_neg])
  · rw [Function.update_of_ne hi, Function.update_of_ne hj]
    exact le_add_of_nonneg_right hv

/-- The moment after a jump. -/
theorem pairSum_jump_le [Nontrivial ι] {q : Site → ℝ} {w : (ι → Site) → ℝ} (hq : ∀ v, 0 ≤ q v) (hq1 : HasSum q 1) (hw : ∀ x, 0 ≤ w x) (hs : Shift w) {k : ℕ} {A C : ℝ} (hA : 0 ≤ A)
    (hC : 0 ≤ C) (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s + t) ^ k ≤ A * s ^ k + C * t ^ k) (l i₀ i j : ι) :
    pairSum (jumpShape q l w) i₀ k i j ≤ ENNReal.ofReal A * pairSum w i₀ k i j + ENNReal.ofReal C * (pairSum w i₀ 0 i j * siteMoment q k) := by
  obtain ⟨i₁, hi⟩ := exists_ne l
  rw [pairSum_move (shift_jumpShape hs l) i₀ i₁, pairSum_move hs i₀ i₁, pairSum_move hs i₀ i₁ 0]
  have hQ : ∑' v, ENNReal.ofReal (q v) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hq hq1.summable, hq1.tsum_eq, ENNReal.ofReal_one]
  refine (tsum_jump_le hq hw (fun x => ENNReal.ofReal (siteNorm (x i - x j) ^ k)) hi).trans ?_
  have h1 (x : Pin i₁) : ∑' v : Site, ENNReal.ofReal (w x.1) * ENNReal.ofReal (q v) *
        ENNReal.ofReal (siteNorm (Function.update x.1 l (x.1 l + v) i - Function.update x.1 l (x.1 l + v) j) ^ k) ≤
      ENNReal.ofReal A * (ENNReal.ofReal (w x.1) * ENNReal.ofReal (siteNorm (x.1 i - x.1 j) ^ k)) + ENNReal.ofReal C * (ENNReal.ofReal (w x.1) * siteMoment q k) := by
    calc _ ≤ ∑' v : Site, (ENNReal.ofReal A * (ENNReal.ofReal (w x.1) * ENNReal.ofReal (siteNorm (x.1 i - x.1 j) ^ k)) * ENNReal.ofReal (q v) +
          ENNReal.ofReal C * ENNReal.ofReal (w x.1) * (ENNReal.ofReal (q v) * ENNReal.ofReal (siteNorm v ^ k))) := by
          refine ENNReal.tsum_le_tsum fun v => ?_
          refine (mul_le_mul' le_rfl (ofReal_young hA hC h (siteNorm_nonneg _) (siteNorm_nonneg _) (siteNorm_nonneg _) (norm_update_le x.1 l i j v))).trans_eq ?_
          ring
      _ = _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hQ, mul_one, ENNReal.tsum_mul_left, mul_assoc (ENNReal.ofReal C)]
          rfl
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pairSum_zero]
  rfl

end Jump

section Join

variable [DecidableEq ι] [Fintype ι]

theorem shift_joinShape {R : ℝ} {B : Finset ι} {w : (Option B → Site) → ℝ} {w' : (Option (Bᶜ : Finset ι) → Site) → ℝ} (hw : Shift w) (hw' : Shift w') : Shift (joinShape R B w w') := by
  intro x c
  rw [joinShape, ← ((Equiv.addRight c).prodCongr (Equiv.addRight c)).tsum_eq, joinShape]
  refine tsum_congr fun p => ?_
  have h {S : Finset ι} (a : Site) : attachSite (fun i : S => x i + c) (a + c) = fun o => attachSite (fun i : S => x i) a o + c := by
    funext o
    rcases o with _ | o <;> rfl
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight, add_sub_add_right_eq_sub, h, hw _ c, hw' _ c]

/-- The distance of two points of a join is at most the sum of a distance in each factor and the distance of the removed points. -/
private theorem join_distance (B : Finset ι) (i j : ι) : ∃ (p q : Option B) (p' q' : Option (Bᶜ : Finset ι)), ∀ (y : Option B → Site) (v : Site) (u : Option (Bᶜ : Finset ι) → Site), u none = 0 →
    siteNorm (joinSites B y v u i - joinSites B y v u j) ≤ siteNorm (y p - y q) + siteNorm v + siteNorm (u p' - u q') := by
  have h3 (a b c : Site) : siteNorm (a + b + c) ≤ siteNorm a + siteNorm b + siteNorm c := (siteNorm_add _ _).trans (add_le_add (siteNorm_add _ _) le_rfl)
  have h0 : siteNorm 0 = 0 := by rw [siteNorm, show siteToSpace 0 = 0 by ext; simp [siteToSpace], norm_zero]
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
  · refine ⟨some ⟨i, hi⟩, some ⟨j, hj⟩, none, none, fun y v u _ => ?_⟩
    rw [joinSites, joinSites, dite_eq_left hi, dite_eq_left hj, sub_self, h0, add_zero]
    exact le_add_of_nonneg_right (siteNorm_nonneg v)
  · refine ⟨some ⟨i, hi⟩, none, none, some ⟨j, mem_compl.2 hj⟩, fun y v u hu => ?_⟩
    rw [joinSites, joinSites, dite_eq_left hi, dite_eq_right hj]
    refine le_of_eq_of_le (congrArg siteNorm ?_) (h3 _ _ _)
    rw [hu]; abel
  · refine ⟨none, some ⟨j, hj⟩, some ⟨i, mem_compl.2 hi⟩, none, fun y v u hu => ?_⟩
    rw [joinSites, joinSites, dite_eq_right hi, dite_eq_left hj, ← siteNorm_neg v]
    refine le_of_eq_of_le (congrArg siteNorm ?_) (h3 _ _ _)
    rw [hu]; abel
  · refine ⟨none, none, some ⟨i, mem_compl.2 hi⟩, some ⟨j, mem_compl.2 hj⟩, fun y v u hu => ?_⟩
    rw [joinSites, joinSites, dite_eq_right hi, dite_eq_right hj, add_sub_add_left_eq_sub, sub_self, h0, zero_add]
    exact le_add_of_nonneg_left (siteNorm_nonneg v)

/-- The moment of a join. -/
theorem pairSum_join_le {R : ℝ} (hK : ∀ x, 0 ≤ smoothingKernel R x) (hK1 : HasSum (smoothingKernel R) 1) (B : Finset ι) (hB : B.Nonempty) {w : (Option B → Site) → ℝ}
    {w' : (Option (Bᶜ : Finset ι) → Site) → ℝ} (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x) (hs : Shift w) (hs' : Shift w') (k : ℕ) (i₀ i j : ι) {M M₀ M' M₀' : ℝ≥0∞}
    (hM : ∀ p₀ p q, pairSum w p₀ k p q ≤ M) (hM₀ : ∀ p₀ p q, pairSum w p₀ 0 p q ≤ M₀) (hM' : ∀ p₀ p q, pairSum w' p₀ k p q ≤ M') (hM₀' : ∀ p₀ p q, pairSum w' p₀ 0 p q ≤ M₀') :
    pairSum (joinShape R B w w') i₀ k i j ≤ ENNReal.ofReal (3 ^ k) * (M * M₀' + M₀ * siteMoment (smoothingKernel R) k * M₀' + M₀ * M') := by
  obtain ⟨i₁, hi₁⟩ := hB
  have hQ : ∑' v, ENNReal.ofReal (smoothingKernel R v) = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hK hK1.summable, hK1.tsum_eq, ENNReal.ofReal_one]
  obtain ⟨p, q, p', q', hd⟩ := join_distance B i j
  rw [pairSum_move (shift_joinShape hs hs') i₀ i₁]
  refine (tsum_join_le hK B hw hw' hs' (fun x => ENNReal.ofReal (siteNorm (x i - x j) ^ k)) hi₁).trans ?_
  let W (y : Pin (some ⟨i₁, hi₁⟩ : Option B)) := ENNReal.ofReal (w y.1)
  let W' (u : Pin (none : Option (Bᶜ : Finset ι))) := ENNReal.ofReal (w' u.1)
  let N (x : Site) := ENNReal.ofReal (siteNorm x ^ k)
  let Q (v : Site) := ENNReal.ofReal (smoothingKernel R v)
  have h1 (t : Pin (some ⟨i₁, hi₁⟩ : Option B) × Site × Pin (none : Option (Bᶜ : Finset ι))) :
      ENNReal.ofReal (siteNorm (joinSites B t.1.1 t.2.1 t.2.2.1 i - joinSites B t.1.1 t.2.1 t.2.2.1 j) ^ k) ≤
        ENNReal.ofReal (3 ^ k) * (N (t.1.1 p - t.1.1 q) + N t.2.1 + N (t.2.2.1 p' - t.2.2.1 q')) := by
    have h2 := ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (siteNorm_nonneg _) (hd t.1.1 t.2.1 t.2.2.1 t.2.2.2) k).trans
      (three_add_pow_le k (siteNorm_nonneg _) (siteNorm_nonneg _) (siteNorm_nonneg _)))
    have h3 (x : Site) : 0 ≤ siteNorm x ^ k := pow_nonneg (siteNorm_nonneg x) k
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (add_nonneg (h3 _) (h3 _)) (h3 _), ENNReal.ofReal_add (h3 _) (h3 _)] at h2
  refine (ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (h1 t)).trans ?_
  have h4 : ∑' t : Pin (some ⟨i₁, hi₁⟩ : Option B) × Site × Pin (none : Option (Bᶜ : Finset ι)), Q t.2.1 * (W t.1 * W' t.2.2) *
      (ENNReal.ofReal (3 ^ k) * (N (t.1.1 p - t.1.1 q) + N t.2.1 + N (t.2.2.1 p' - t.2.2.1 q'))) =
      ENNReal.ofReal (3 ^ k) * ((∑' y, W y * N (y.1 p - y.1 q)) * (∑' v, Q v) * (∑' u, W' u) + (∑' y, W y) * (∑' v, Q v * N v) * (∑' u, W' u) +
        (∑' y, W y) * (∑' v, Q v) * ∑' u, W' u * N (u.1 p' - u.1 q')) := by
    have h5 (f : Pin (some ⟨i₁, hi₁⟩ : Option B) → ℝ≥0∞) (f₁ : Site → ℝ≥0∞) (f₂ : Pin (none : Option (Bᶜ : Finset ι)) → ℝ≥0∞) :
        ∑' t : Pin (some ⟨i₁, hi₁⟩ : Option B) × Site × Pin (none : Option (Bᶜ : Finset ι)), f t.1 * f₁ t.2.1 * f₂ t.2.2 = (∑' y, f y) * (∑' v, f₁ v) * ∑' u, f₂ u := by
      simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [← h5, ← h5, ← h5, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => by ring
  refine h4.trans_le (mul_le_mul' le_rfl ?_)
  rw [hQ, mul_one, mul_one]
  have e1 : ∑' y, W y ≤ M₀ := (pairSum_zero w _ none none).symm.trans_le (hM₀ _ _ _)
  have e2 : ∑' u, W' u ≤ M₀' := (pairSum_zero w' _ none none).symm.trans_le (hM₀' _ _ _)
  exact add_le_add (add_le_add (mul_le_mul' (hM _ p q) e2) (mul_le_mul' (mul_le_mul' e1 le_rfl) e2)) (mul_le_mul' e1 (hM' _ p' q'))

end Join

/-! ### The weights of the cumulants -/

section Weights

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} [Fintype κ] [DecidableEq κ]

theorem shapeWeight_nonneg (hp : IsFlowParam ε g lam) (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) (hκ : Fintype.card κ = 2 * n) (x : κ → Site) : 0 ≤ shapeWeight ε g lam R x :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg ENNReal.toReal_nonneg _)) (FlowRunning.cumulant_nonneg hp hR κ (by rw [hκ]; exact even_two_mul n) (by omega) x)

theorem shapeWeight_shift (hp : IsFlowParam ε g lam) (hR : 0 < R) : Shift (shapeWeight ε g lam R : (κ → Site) → ℝ) := fun x c => by
  rw [shapeWeight, shapeWeight, Scaled.cumulant_translate hp hR]

theorem shapeWeight_reindex [Fintype ι] [DecidableEq ι] (e : κ ≃ ι) (x : ι → Site) : shapeWeight ε g lam R (x ∘ e) = shapeWeight ε g lam R x := by
  rw [shapeWeight, shapeWeight, FlowEquations.signedCumulant_comp_equiv, Fintype.card_congr e]

/-- The moment of order `k` of all distances under `μ_{n,R}`, for every set of labels, is at most `A`. -/
@[expose] def OrderBound (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (n k : ℕ) (A : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = 2 * n → ∀ i₀ i j : κ, pairSum (shapeWeight ε g lam R) i₀ k i j ≤ ENNReal.ofReal A

theorem OrderBound.mono {n k : ℕ} {A A' : ℝ} (h : OrderBound ε g lam R n k A) (hA : A ≤ A') : OrderBound ε g lam R n k A' :=
  fun κ _ _ hκ i₀ i j => (h κ hκ i₀ i j).trans (ENNReal.ofReal_le_ofReal hA)

theorem orderBound_of_fin (hp : IsFlowParam ε g lam) (hR : 0 < R) {n k : ℕ} {A : ℝ}
    (h : ∀ i j : Fin (2 * n), ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (shapeWeight ε g lam R x.1) * ENNReal.ofReal (siteNorm (x.1 i - x.1 j) ^ k) ≤ ENNReal.ofReal A) :
    OrderBound ε g lam R n k A := by
  intro κ _ _ hκ i₀ i j
  let e : κ ≃ Fin (2 * n) := Fintype.equivFinOfCardEq hκ
  refine le_of_eq_of_le ?_ (h (e i) (e j))
  rw [← tsum_pin_fin (shift_pairTerm (shapeWeight_shift hp hR) k (e i) (e j)) e i₀]
  refine tsum_congr fun x => ?_
  simp only [shapeWeight_reindex, Function.comp_apply, Equiv.symm_apply_apply]

end Weights

end Phi44Eps.Proofs.Present
