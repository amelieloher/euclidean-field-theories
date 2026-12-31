module

public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Proofs.Hist.BirthScore.Estimate
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Hist.InverseSupport.Main
import SigmaModel.Proofs.Hist.Balance.Insertion
import SigmaModel.Proofs.Hist.WordCount.Proof
import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `HistoryBirthScore` (u.hist.fisher, P2:L2110–2128)

The score of the history law is square integrable, adding a history changes it by
the score of the birth rate, and the birth scores have an exponentially small
second moment with the reciprocal spatial weight.

Only the first moment of the members at one block is used: the patches of the
members of a collection are disjoint, so at most one of them moves a given block,
and the second moment of `J_x` in the paper's Step 4 (P2:L2116–2126) is not needed.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal Topology

namespace SigmaModel

namespace HistoryBirthScore

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ} {r : State X Y n} {E : Set d.Word} {M : ℝ}

theorem eventually_small (Bc c : ℝ) (Q P : ℕ) (hc : 0 < c) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b, b₀ ≤ b →
      Bc * (1 + Real.log b) ^ Q ≤ c / 2 * b ∧ b ^ (2 * P + 2) ≤ Real.exp (c / 8 * b) := by
  have h1 : Filter.Tendsto (fun b : ℝ => Bc * (1 + Real.log b) ^ Q / b) Filter.atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (Real.exp 1)⁻¹ 0 Q
      (inv_ne_zero (Real.exp_ne_zero 1))).comp
      (Filter.tendsto_id.const_mul_atTop (Real.exp_pos 1))
    have h' := h.const_mul Bc
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with b hb
    simp only [Function.comp_apply, id_eq, add_zero]
    rw [Real.log_mul (Real.exp_ne_zero 1) hb.ne', Real.log_exp,
      inv_mul_cancel_left₀ (Real.exp_ne_zero 1), mul_div_assoc]
  have h2 : Filter.Tendsto
      (fun b : ℝ => (c / 8 * b) ^ (2 * P + 2) * Real.exp (-(c / 8 * b))) Filter.atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * P + 2)).comp
      (Filter.tendsto_id.const_mul_atTop (by positivity))
  have e1 := h1.eventually_le_const (half_pos hc)
  have e2 := h2.eventually_le_const (show 0 < (c / 8) ^ (2 * P + 2) by positivity)
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (Filter.eventually_ge_atTop 1)))
  refine ⟨max b₀ 1, le_max_right _ _, fun b hb => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hb₀ b ((le_max_left _ _).trans hb)
  have hb0 : 0 < b := by linarith
  refine ⟨(div_le_iff₀ hb0).mp h3, ?_⟩
  rw [mul_pow, Real.exp_neg, mul_assoc] at h4
  have h6 := le_of_mul_le_mul_left (h4.trans_eq (mul_one _).symm)
    (show 0 < (c / 8) ^ (2 * P + 2) by positivity)
  rwa [← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h6

/-! ### Sums over members and words -/

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [NeZero R] in
theorem sum_members {A : Type*} [AddCommMonoid A] (γ : d.Collection) (f : d.Word → A) :
    (∑ j : J, match γ j with
      | Sum.inl _ => 0
      | Sum.inr g => f g) = ((memberList γ).map f).sum := by
  classical
  let G : J → A := fun j => match γ j with
    | Sum.inl _ => 0
    | Sum.inr g => f g
  have h1 : ∑ j : J, G j = ∑ j ∈ members γ, G j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [G]
    cases h : γ j with
    | inl u => rfl
    | inr g => simp [h] at hj
  have h2 : ∑ j ∈ members γ, G j = (((members γ).sort (· ≤ ·)).map G).sum := by
    conv_lhs => rw [← (members γ).sort_toFinset (· ≤ ·)]
    exact List.sum_toFinset G ((members γ).sort_nodup (· ≤ ·))
  have h3 : ∀ l : List J,
      (l.map G).sum = ((l.filterMap fun j => (γ j).getRight?).map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      cases h : γ j with
      | inl u =>
        rw [List.filterMap_cons_none (by simp [h])]
        simp [G, h]
      | inr g =>
        rw [List.filterMap_cons_some (b := g) (by simp [h]), List.map_cons, List.sum_cons]
        simp [G, h]
  exact h1.trans (h2.trans (h3 _))

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurable_of_shape {β : Type*} [MeasurableSpace β] (f : Shape J d.budget → β) :
    Measurable fun g : d.Word => f g.1 :=
  measurable_sigma_of _ fun s => (measurable_const : Measurable fun _ => f s)

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [NeZero R] in
theorem lintegral_history_mono {F G : d.Word → ℝ≥0∞} (hG : Measurable G)
    (h : ∀ g : d.Word, g.IsHistory d.cap → F g ≤ G g) :
    ∫⁻ g, F g ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
      ∫⁻ g, G g ∂historyReference (rules := d.rules) (budget := d.budget) d.cap :=
  setLIntegral_mono hG h

/-- A test function summed over the members, each removed from the collection. -/
@[expose] noncomputable def removed (F : d.Collection × d.Word → ℝ≥0∞) (γ : d.Collection) :
    ℝ≥0∞ :=
  ∑ j : J, match γ j with
    | Sum.inl _ => 0
    | Sum.inr g => F (Collection.erase γ j, g)

/-- Palm balance at one volume and one exterior state (P2:L2054–2058). -/
@[expose] def Balance (d : StepData X Y (Site R R) J n) (E : Set d.Word) (r : State X Y n) : Prop :=
  ∀ F : d.Collection × d.Word → ℝ≥0∞, Measurable F →
    ∫⁻ γ, removed F γ ∂d.π E r =
      ∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * F (γ, g)
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ∂d.π E r

/-- The summand of the word sum, restricted to words containing the block. -/
@[expose] noncomputable def H (d : StepData X Y (Site R R) J n) (c p : ℝ) (y : Site R R)
    (g : d.Word) : ℝ≥0∞ :=
  if y ∈ g.sites then
    ENNReal.ofReal (Real.exp (-c * d.b * g.1.count + p * (g.1.count + setDiameter g.sites)))
  else 0

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurable_H (c p : ℝ) (y : Site R R) : Measurable (H d c p y) :=
  measurable_of_shape (d := d) fun s =>
    if y ∈ s.1.biUnion (fun j => (d.rules j).patch) then
      ENNReal.ofReal (Real.exp (-c * d.b * s.count +
        p * (s.count + setDiameter (s.1.biUnion fun j => (d.rules j).patch))))
    else 0

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [NeZero R] in
theorem lintegral_H {c p B : ℝ} {y : Site R R}
    (h : ∫⁻ g in {g : d.Word | y ∈ g.sites},
        ENNReal.ofReal (Real.exp (-c * d.b * g.1.count +
          p * (g.1.count + setDiameter g.sites)))
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ ENNReal.ofReal B) :
    ∫⁻ g, H d c p y g ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
      ENNReal.ofReal B := by
  have hm : MeasurableSet {g : d.Word | y ∈ g.sites} :=
    measurable_of_shape (d := d) (fun s => y ∈ s.1.biUnion fun j => (d.rules j).patch)
      (MeasurableSet.singleton True) |>.congr (by
        ext g
        change ((y ∈ g.sites) = True) ↔ y ∈ g.sites
        exact eq_iff_iff.trans (iff_true_right trivial))
  refine le_trans (le_of_eq ?_) h
  rw [← lintegral_indicator hm]
  refine lintegral_congr fun g => ?_
  by_cases hy : y ∈ g.sites <;> simp [H, hy]

/-- The sum over the nearest site of the history (P2:L2125–2126). -/
theorem Words.W_le (hW : Words d C P c₀ cPath r M) (hM : M ≤ c₀ / 2 * d.b) {α p : ℝ}
    (hp1 : α / 16 ≤ p) (hp2 : C ^ 4 ≤ p) (x : Site R R) (g : d.Word)
    (hg : g.IsHistory d.cap) :
    ENNReal.ofReal (W d x M c₀ (C ^ 4) α g) ≤
      ∑ y, ENNReal.ofReal (Real.exp (-(α / 2) * siteDist x y)) * H d (c₀ / 2) p y g := by
  obtain ⟨y, hy, hyd⟩ := exists_mem_setDistance x (hW.nonempty g hg)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ y))
  rw [H, ite_eq_left hy, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [W, ← hyd, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have hk : (0 : ℝ) ≤ g.1.count := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ setDiameter g.sites := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hM hk, mul_le_mul_of_nonneg_right hp1 hD,
    mul_le_mul_of_nonneg_right hp2 hk]

/-- The rate times a power of the number of failures is summable. -/
theorem Words.rate_mul_le (hW : Words d C P c₀ cPath r M) (hM : M ≤ c₀ / 2 * d.b) {p : ℝ}
    (hp0 : 0 ≤ p) (hp2 : C ^ 4 ≤ p) (x : Site R R) (γ : d.Collection) (g : d.Word)
    (hg : g.IsHistory d.cap) :
    ENNReal.ofReal (d.rate E r γ g) *
        ENNReal.ofReal (if x ∈ g.sites then (C ^ 4) ^ g.1.count else 0) ≤
      H d (c₀ / 2) p x g := by
  classical
  by_cases hx : x ∈ g.sites
  swap
  · rw [ite_eq_right hx, ENNReal.ofReal_zero, mul_zero]
    exact zero_le
  have hC : 0 ≤ C := zero_le_one.trans hW.rules.positive.1
  have hr := hW.rate_le (E := E) γ g
  rw [ite_eq_left hg] at hr
  have hL : (C ^ 4) ^ g.1.count ≤ Real.exp (C ^ 4 * g.1.count) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (pow_nonneg hC 4)
      (by linarith [Real.add_one_le_exp (C ^ 4)]) _
  rw [ite_eq_left hx, H, ite_eq_left hx, ← ENNReal.ofReal_mul' (pow_nonneg (pow_nonneg hC 4) _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul hr hL (pow_nonneg (pow_nonneg hC 4) _)
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hk : (0 : ℝ) ≤ g.1.count := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ setDiameter g.sites := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hM hk, mul_nonneg hp0 hD,
    mul_le_mul_of_nonneg_right hp2 hk]

/-! ### The logarithmic derivative of a local factor, measurably in the word -/

/-- A measurable version of the logarithmic derivative of the local factor. -/
@[expose] noncomputable def qm (d : StepData X Y (Site R R) J n) (r : State X Y n)
    (z : X ⊕ Y) (v : Amb n) (g : d.Word) : ℝ :=
  Filter.liminf (fun k : ℕ => (1 / ((k : ℝ) + 1))⁻¹ *
    (d.localWeight g (curve r z v (1 / ((k : ℝ) + 1))) - d.localWeight g r)) Filter.atTop /
    d.localWeight g r

theorem measurable_qm (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (r : State X Y n) (z : X ⊕ Y) (v : Amb n) : Measurable (qm d r z v) := by
  refine Measurable.div (Measurable.liminf fun k => ?_) (measurable_localWeight h hs r)
  exact ((measurable_localWeight h hs _).sub (measurable_localWeight h hs r)).const_mul _

theorem qm_eq (hF : Facts d C P c₀ cPath r) {g : d.Word} (hg : g.IsHistory d.cap)
    (z : X ⊕ Y) (v : Amb n) : qm d r z v g = qf d r z v g := by
  have h := (hasDerivAt_jet (hF.diffFactor hg) z v).tendsto_slope_zero
  have hu : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Filter.Eventually.of_forall fun k => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
  have h' := h.comp hu
  simp only [Function.comp_def, zero_add, curve_zero, smul_eq_mul] at h'
  unfold qm qf
  rw [h'.liminf_eq]

/-! ### The two integrals over the history law -/

/-- The moment of the members at a block (P2:L2059, L2125). -/
theorem Words.lintegral_moment (hW : Words d C P c₀ cPath r M) (hM : M ≤ c₀ / 2 * d.b)
    {p B : ℝ} (hp0 : 0 ≤ p) (hp2 : C ^ 4 ≤ p) (x : Site R R)
    [IsProbabilityMeasure (d.π E r)] (hbal : Balance d E r)
    (hH : ∫⁻ g, H d (c₀ / 2) p x g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ ENNReal.ofReal B) :
    ∫⁻ γ, ENNReal.ofReal (moment x (C ^ 4) γ) ∂d.π E r ≤ ENNReal.ofReal B := by
  have hC : 0 ≤ C := zero_le_one.trans hW.rules.positive.1
  let F : d.Word → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (if x ∈ g.sites then (C ^ 4) ^ g.1.count else 0)
  have hF : Measurable F := measurable_of_shape (d := d) fun s =>
    ENNReal.ofReal (if x ∈ s.1.biUnion (fun j => (d.rules j).patch) then
      (C ^ 4) ^ s.count else 0)
  have h1 : ∀ γ : d.Collection, ENNReal.ofReal (moment x (C ^ 4) γ) =
      removed (fun p => F p.2) γ := by
    intro γ
    rw [removed, moment, ← sum_members γ, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun j _ => ?_
      cases γ j with
      | inl u => exact ENNReal.ofReal_zero
      | inr g => rfl
    · intro j _
      cases γ j with
      | inl u => exact le_rfl
      | inr g =>
        dsimp only
        split
        · exact pow_nonneg (pow_nonneg hC 4) _
        · exact le_rfl
  rw [lintegral_congr h1, hbal (fun p => F p.2) (hF.comp measurable_snd)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal B) fun γ => ?_).trans (by simp)
  refine (lintegral_history_mono (measurable_H _ _ _) fun g hg => ?_).trans hH
  exact hW.rate_mul_le hM hp0 hp2 x γ g hg

/-- The members' logarithmic derivatives are square integrable at a fixed volume. -/
theorem Words.lintegral_qm (hW : Words d C P c₀ cPath r M) (hM : M ≤ c₀ / 2 * d.b)
    {p B : ℝ} (hp0 : 0 ≤ p) (z : X ⊕ Y) {v : Amb n} (hv : ‖v‖ ≤ 1)
    [IsProbabilityMeasure (d.π E r)] (hbal : Balance d E r)
    (hH : ∫⁻ g, H d (c₀ / 2) p (d.blockOf z) g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ ENNReal.ofReal B) :
    ∫⁻ γ, removed (fun p => ENNReal.ofReal (qm d r z v p.2 ^ 2)) γ ∂d.π E r ≤
      2 * ENNReal.ofReal B := by
  have hF : Measurable fun g : d.Word => ENNReal.ofReal (qm d r z v g ^ 2) :=
    ((measurable_qm hW.rules hW.smooth r z v).pow_const 2).ennreal_ofReal
  rw [hbal (fun p => ENNReal.ofReal (qm d r z v p.2 ^ 2)) (hF.comp measurable_snd)]
  refine (lintegral_mono (g := fun _ => 2 * ENNReal.ofReal B) fun γ => ?_).trans (by simp)
  refine (lintegral_history_mono (G := fun g => 2 * H d (c₀ / 2) p (d.blockOf z) g)
    ((measurable_H _ _ _).const_mul _) fun g hg => ?_).trans ?_
  swap
  · rw [lintegral_const_mul _ (measurable_H _ _ _)]
    exact mul_le_mul_right hH _
  by_cases ha : d.admits E r γ g
  swap
  · unfold StepData.rate
    rw [ite_eq_right ha, ENNReal.ofReal_zero, zero_mul]
    exact zero_le
  have hpos := ha.2.2.2.1
  rw [qm_eq hW.toFacts hg]
  by_cases hx : d.blockOf z ∈ g.sites
  swap
  · rw [q_eq_zero hW.toFacts hg z v hx]
    simp
  have hrate : d.rate E r γ g = d.localWeight g r *
      Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) := by
    unfold StepData.rate
    rw [ite_eq_left ha]
  have hreal : d.rate E r γ g * qf d r z v g ^ 2 ≤
      2 * Real.exp (M * g.1.count - d.b * (c₀ * g.1.count)) := by
    have h1 := Real.exp_le_exp.mpr (exponent_drop hW.toFacts ha)
    have h2 := hW.sq_q_le hg hpos z hv
    rw [hrate, sub_eq_add_neg (M * _), Real.exp_add]
    calc _ = Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) *
          (qf d r z v g ^ 2 * d.localWeight g r) := by ring
      _ ≤ Real.exp (-(d.b * (c₀ * g.1.count))) * (2 * Real.exp (M * g.1.count)) :=
        mul_le_mul h1 h2 (mul_nonneg (sq_nonneg _) hpos.le) (Real.exp_pos _).le
      _ = _ := by ring
  rw [← ENNReal.ofReal_mul' (sq_nonneg _), H, ite_eq_left hx]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
  have hk : (0 : ℝ) ≤ g.1.count := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ setDiameter g.sites := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hM hk, mul_nonneg hp0 hD, mul_nonneg hp0 hk]

/-- The score is square integrable. -/
theorem Words.integrable_score (hW : Words d C P c₀ cPath r M) (hM : M ≤ c₀ / 2 * d.b)
    {α : ℝ} (hα : 0 ≤ α) {sStar : ℕ} (hi : Incoming d C P α sStar) {p B : ℝ}
    (hp0 : 0 ≤ p) (z : X ⊕ Y) {v : Amb n} (hv : ‖v‖ ≤ 1)
    [IsProbabilityMeasure (d.π E r)]
    (hm : Measurable (d.score E r z v)) (hbal : Balance d E r)
    (hH : ∫⁻ g, H d (c₀ / 2) p (d.blockOf z) g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ ENNReal.ofReal B) :
    Integrable (fun γ => (d.score E r z v γ) ^ 2) (d.π E r) := by
  have hC : 0 ≤ C := zero_le_one.trans hW.rules.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans hW.rules.positive.2.1
  set x := d.blockOf z with hx
  set N : ℝ := 1 + Fintype.card J * (C ^ 4) ^ d.budget with hN
  set D : ℝ := d.b * (C * (C * d.b ^ P * N) + C * (C * d.b ^ P * 1)) with hD
  have hDE : ∀ γ : d.Collection, d.active E r γ → |DE d r z v γ| ≤ D := by
    intro γ hγ
    refine (abs_DE_le hW.toFacts hα hi (hW.toFacts.undo_mem hγ) z hv).trans ?_
    have h1 : (C ^ 2) ^ hits x γ ≤ N := by
      have h2 := pow_hits_le hW.rules x hγ.2.1
      have h3 : 1 ≤ (C ^ 2) ^ hits x γ := one_le_pow₀ (one_le_pow₀ hW.rules.positive.1)
      have h4 : moment x (C ^ 4) γ ≤ Fintype.card J * (C ^ 4) ^ d.budget := by
        rw [moment, ← sum_members γ]
        refine (Finset.sum_le_card_nsmul _ _ ((C ^ 4) ^ d.budget) fun j _ => ?_).trans_eq
          (nsmul_eq_mul _ _)
        cases γ j with
        | inl u => exact pow_nonneg (pow_nonneg hC 4) _
        | inr g =>
          have hcount : g.1.count ≤ d.budget := by
            refine le_trans (Finset.card_le_univ _) ?_
            rw [Fintype.card_fin]
            exact Nat.le_of_lt_succ g.1.2.1.isLt
          dsimp only
          split
          · exact pow_le_pow_right₀ (one_le_pow₀ hW.rules.positive.1) hcount
          · exact pow_nonneg (pow_nonneg hC 4) _
      have h5 : (C ^ 2) ^ hits x γ ≤ ((C ^ 2) ^ hits x γ) ^ 2 :=
        le_self_pow₀ h3 two_ne_zero
      rw [hN]
      exact h5.trans (h2.trans (by linarith))
    rw [hD, ← hx]
    have hCb : 0 ≤ C * d.b ^ P := mul_nonneg hC (pow_nonneg hb _)
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hb
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCb) hC
  have hpt : ∀ γ : d.Collection, ENNReal.ofReal (d.score E r z v γ ^ 2) ≤
      ENNReal.ofReal (2 * D ^ 2) + ENNReal.ofReal (2 * Fintype.card J) *
        removed (fun p => ENNReal.ofReal (qm d r z v p.2 ^ 2)) γ := by
    intro γ
    by_cases hγ : d.active E r γ
    swap
    · have h0 : d.score E r z v γ = 0 := by
        unfold StepData.score
        rw [ite_eq_right hγ]
      rw [h0, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
    let t : J → ℝ := fun j => match γ j with
      | Sum.inl _ => 0
      | Sum.inr g => qm d r z v g
    have hsum : ∑ j, t j = ((memberList γ).map (qf d r z v)).sum := by
      rw [sum_members γ (qm d r z v)]
      exact congrArg List.sum (List.map_congr_left fun g hg =>
        qm_eq hW.toFacts (member_history hγ.2.1 hg) z v)
    have htsum : removed (fun p => ENNReal.ofReal (qm d r z v p.2 ^ 2)) γ =
        ENNReal.ofReal (∑ j, t j ^ 2) := by
      rw [removed, ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [t]
      cases γ j with
      | inl u => simp
      | inr g => rfl
    rw [htsum, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [(score_facts hW.toFacts hγ z hv).1, ← hsum]
    have h1 : (∑ j, t j) ^ 2 ≤ Fintype.card J * ∑ j, t j ^ 2 :=
      _root_.sq_sum_le_card_mul_sum_sq
    have h2 : DE d r z v γ ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hDE γ hγ) 2
    nlinarith [sq_nonneg (DE d r z v γ - ∑ j, t j)]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun γ => sq_nonneg _)]
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
  exact (hW.lintegral_qm hM hp0 z hv hbal hH).trans_lt
    (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)

end HistoryBirthScore

open HistoryBirthScore

/-- u.hist.fisher (P2:L2110–2128). -/
theorem HistoryBirthScore.proof : HistoryBirthScore.Stmt := by
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨Bc, Q, b₁, -, hb₁, hcount⟩ := HistoryWordCount.proof n hn C P c₀ cPath hC hc₀ hcP
  set p : ℝ := α / 16 + C ^ 4 + 1 with hp
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hp0 : 0 ≤ p := by positivity
  have hp1 : α / 16 ≤ p := by
    have := pow_nonneg hC0 4
    linarith
  have hp2 : C ^ 4 ≤ p := by linarith
  obtain ⟨Bw, b₂, hBw, -, hsum⟩ :=
    HistoryWordSum.proof n hn C P c₀ cPath hC hc₀ hcP p (c₀ / 2) hp0 (half_pos hc₀)
  obtain ⟨S, hS, hexp⟩ := CompactLocalCentres.exp_siteDist_sum (half_pos hα)
  obtain ⟨b₃, hb₃, hsmall⟩ := eventually_small Bc c₀ Q P hc₀
  set K : ℝ := 4 + 2 * (2 * C ^ 2 * Real.exp α) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  refine ⟨K * S * Bw * (1 + Bw), c₀ / 8, max b₁ (max b₂ b₃), by positivity, by positivity,
    hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hrules hsmooth hi E hE r hr z v hv u hu0 hu
  have hb₁' : b₁ ≤ d.b := (le_max_left _ _).trans hb
  have hb₂' : b₂ ≤ d.b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hb₃' : b₃ ≤ d.b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hbpos : 0 ≤ d.b := zero_le_one.trans hrules.positive.2.1
  obtain ⟨hM, hbP⟩ := hsmall d.b hb₃'
  have hwords := (hcount R hR X Y J d hb₁' hrules hsmooth).2
  have hsupp := (HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d
    hrules hsmooth).1 r hr
  have hW : Words d C P c₀ cPath r (logarithmic Bc Q d.b) :=
    { rules := hrules
      smooth := hsmooth
      chart := hr
      factor := fun g hg => (hwords g hg).2.2.1
      support := fun γ hγ hcl => ⟨(hsupp γ hγ hcl).1, fun g hg h3 h4 =>
        ((hsupp γ hγ hcl).2 g hg h3 h4).2⟩
      nonempty := fun g hg => (hwords g hg).1
      jets := fun g hg => (hwords g hg).2.2.2 }
  have hM' : logarithmic Bc Q d.b ≤ c₀ / 2 * d.b := hM
  have hnorm := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d
    hrules hsmooth E hE
  have hweight : Measurable (Function.uncurry (d.weights E).weight) := hnorm.2.2.1
  have : IsProbabilityMeasure (d.π E r) := (hnorm.2.2.2.2.2 r hr).2.2.1
  have hbal : Balance d E r := by
    intro F hF
    refine (lintegral_congr fun γ => ?_).trans
      (HistoryInsertionBalance.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d
        hrules hsmooth E hE r hr F hF)
    refine Finset.sum_congr rfl fun j _ => ?_
    cases γ j <;> rfl
  set A : ℝ := Bw * Real.exp (-(c₀ / 2) * d.b / 2) with hA
  have hA0 : 0 ≤ A := mul_nonneg hBw.le (Real.exp_pos _).le
  have hHy : ∀ y, ∫⁻ g, H d (c₀ / 2) p y g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ ENNReal.ofReal A :=
    fun y => lintegral_H (hsum R hR X Y J d hb₂' hrules hsmooth y)
  have hAB : ENNReal.ofReal A ≤ ENNReal.ofReal Bw := by
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hBw.le ?_)
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hc₀.le hbpos]
  have hm := measurable_score (E := E) hW.toFacts hweight z hv
  refine ⟨hm, ?_, fun γ g hg => score_insert hW.toFacts hg z hv, ?_⟩
  · exact hW.integrable_score hM' hα.le hi hp0 z hv hm hbal (hHy _)
  set x := d.blockOf z with hx
  set Sw : d.Word → ℝ≥0∞ := fun g =>
    ∑ y, ENNReal.ofReal (Real.exp (-(α / 2) * siteDist x y)) * H d (c₀ / 2) p y g with hSw
  have hSm : Measurable Sw :=
    Finset.measurable_fun_sum _ fun y _ => (measurable_H _ _ _).const_mul _
  have hSi : ∫⁻ g, Sw g ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
      ENNReal.ofReal S * ENNReal.ofReal A := by
    rw [hSw, lintegral_finsetSum _ fun y _ => (measurable_H _ _ _).const_mul _]
    have h3 : ∑ y, ENNReal.ofReal (Real.exp (-(α / 2) * siteDist x y)) ≤ ENNReal.ofReal S := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (hexp R x)
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) ((Finset.sum_mul _ _ _).symm.le.trans
      (mul_le_mul_left h3 _))
    rw [lintegral_const_mul _ (measurable_H _ _ _)]
    exact mul_le_mul_right (hHy y) _
  set T : ℝ := K * d.b ^ (2 * P + 2) with hT
  have hT0 : 0 ≤ T := mul_nonneg hK0.le (pow_nonneg hbpos _)
  have hinner : ∀ γ : d.Collection, (∫⁻ g, ENNReal.ofReal
        (d.rate E r γ g * (d.birthScore E r z v γ g) ^ 2 / spatialWeight d x u g)
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap) ≤
      ENNReal.ofReal T * (1 + ENNReal.ofReal (moment x (C ^ 4) γ)) *
        (ENNReal.ofReal S * ENNReal.ofReal A) := by
    intro γ
    have hMo : 0 ≤ moment x (C ^ 4) γ := moment_nonneg x (pow_nonneg hC0 4) γ
    refine (lintegral_history_mono
      (G := fun g => ENNReal.ofReal T * (1 + ENNReal.ofReal (moment x (C ^ 4) γ)) * Sw g)
      (hSm.const_mul _) fun g hg => ?_).trans ?_
    swap
    · rw [lintegral_const_mul _ hSm]
      exact mul_le_mul_right hSi _
    by_cases ha : d.admits E r γ g
    swap
    · unfold StepData.rate
      rw [ite_eq_right ha, zero_mul, zero_div, ENNReal.ofReal_zero]
      exact zero_le
    have h3 := hW.pointwise hα.le hi ha z hv hu
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [← hx, ← hK, ← hT, ENNReal.ofReal_mul (mul_nonneg hT0 (by linarith)),
      ENNReal.ofReal_mul hT0, ENNReal.ofReal_add zero_le_one hMo, ENNReal.ofReal_one]
    exact mul_le_mul_right (hW.W_le hM' hp1 hp2 x g hg) _
  have hmom := hW.lintegral_moment hM' hp0 hp2 x hbal ((hHy x).trans hAB)
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (mul_le_mul_left (mul_le_mul_right (add_le_add le_rfl hmom) _) _).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hBw.le,
    ← ENNReal.ofReal_mul hT0, ← ENNReal.ofReal_mul hS0.le,
    ← ENNReal.ofReal_mul (mul_nonneg hT0 (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : d.b ^ (2 * P + 2) * Real.exp (-(c₀ / 2) * d.b / 2) ≤
      Real.exp (-(c₀ / 8) * d.b) := by
    refine (mul_le_mul_of_nonneg_right hbP (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  calc T * (1 + Bw) * (S * A)
      = K * S * Bw * (1 + Bw) *
          (d.b ^ (2 * P + 2) * Real.exp (-(c₀ / 2) * d.b / 2)) := by
        rw [hT, hA]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end SigmaModel
