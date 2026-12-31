module

public import SigmaModel.Proofs.Hist.BirthScore.Curves
public import SigmaModel.Proofs.Hist.BirthScore.Words
import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# Derivatives of the energy after inverse moves

A curve which moves only the spins of one block keeps this property under inverse
moves. Its tangent grows by a factor `C²` for each move which changes the block.
This gives the two derivative bounds of `HistoryBirthScore` (P2:L2116–2119).
-/

public section

open SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.HistoryBirthScore

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ}

/-- A curve of configurations which only moves the block `x`, with its tangent. -/
structure Tracked (d : StepData X Y (Site R R) J n) (x : Site R R) (K : ℝ)
    (γ : ℝ → State X Y n) (W : X ⊕ Y → Amb n) : Prop where
  off : ∀ t z, d.blockOf z ≠ x → joinState (γ t) z = joinState (γ 0) z
  deriv : HasDerivAt (fun t => amb (γ t)) W 0
  bound : ∀ z, ‖W z‖ ≤ K

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem tracked_curve (r : State X Y n) (z : X ⊕ Y) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    ∃ W, Tracked d (d.blockOf z) 1 (curve r z v) W := by
  obtain ⟨W, hW, hb⟩ := hasDerivAt_amb_curve r z v hv
  refine ⟨W, fun t w hw => ?_, hW, hb⟩
  have hne : w ≠ z := fun h => hw (by rw [h])
  rw [joinState_curve_of_ne r hne, joinState_curve_of_ne r hne]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem Tracked.zero_off {x : Site R R} {K : ℝ} {γ : ℝ → State X Y n}
    {W : X ⊕ Y → Amb n} (h : Tracked d x K γ W) {z : X ⊕ Y} (hz : d.blockOf z ≠ x) :
    W z = 0 := by
  have h1 := hasDerivAt_pi.mp h.deriv z
  have h2 : HasDerivAt (fun t => amb (γ t) z) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (amb (γ 0) z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => congrArg Subtype.val (h.off t z hz))
  exact h1.unique h2

omit [DecidableEq X] [DecidableEq Y] in
/-- A move which leaves the block `x` alone keeps the tangent. -/
theorem Tracked.still (h : RuleProperties d C P c₀ cPath) {x : Site R R} {K : ℝ}
    {γ : ℝ → State X Y n} {W : X ⊕ Y → Amb n} (hγ : Tracked d x K γ W)
    (a : Attempt d.rules) (ha : moves x a = false) :
    Tracked d x K (fun t => (attemptMap a).symm (γ t)) W := by
  have hoff : ∀ t z, d.blockOf z ≠ x →
      joinState ((attemptMap a).symm (γ t)) z = joinState ((attemptMap a).symm (γ 0)) z :=
    fun t z hz => symm_block h a (d.blockOf z) _ _
      (fun w hw => hγ.off t w (by rw [hw]; exact hz)) z rfl
  refine ⟨hoff, ?_, hγ.bound⟩
  rw [hasDerivAt_pi]
  intro z
  by_cases hz : d.blockOf z = x
  · refine (hasDerivAt_pi.mp hγ.deriv z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    exact congrArg Subtype.val (symm_off h a (γ t) z (by rw [hz]; exact ha))
  · rw [hγ.zero_off hz]
    exact (hasDerivAt_const (0 : ℝ) (amb ((attemptMap a).symm (γ 0)) z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => congrArg Subtype.val (hoff t z hz))

omit [NeZero R] in
/-- The sum of a linear map over the coordinates of one block. -/
theorem clm_block_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (X ⊕ Y → Amb n) →L[ℝ] E) (W : X ⊕ Y → Amb n) (block : X ⊕ Y → Site R R)
    (x : Site R R) (M K N : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hN : ((Finset.univ.filter fun z => block z = x).card : ℝ) ≤ N)
    (hW : ∀ z, block z ≠ x → W z = 0) (hb : ∀ z, ‖W z‖ ≤ K)
    (hL : ∀ z, block z = x → ∀ w : Amb n, ‖w‖ ≤ 1 → ‖L (Pi.single z w)‖ ≤ M) :
    ‖L W‖ ≤ N * (M * K) := by
  have hL' : ∀ z, block z = x → ∀ w : Amb n, ‖L (Pi.single z w)‖ ≤ M * ‖w‖ := by
    intro z hz w
    by_cases hw : w = 0
    · simp [hw]
    · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have h1 := hL z hz (‖w‖⁻¹ • w) (by simp [norm_smul, hn])
      have he : (Pi.single z w : X ⊕ Y → Amb n) = ‖w‖ • Pi.single z (‖w‖⁻¹ • w) := by
        rw [← Pi.single_smul, smul_inv_smul₀ hn]
      rw [he, map_smul, norm_smul, norm_norm, mul_comm M]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hsum : L W = ∑ z ∈ Finset.univ.filter (fun z => block z = x),
      L (Pi.single z (W z)) := by
    conv_lhs => rw [← Finset.univ_sum_single W, map_sum]
    refine (Finset.sum_filter_of_ne fun z _ hz => ?_).symm
    by_contra hzx
    exact hz (by rw [hW z hzx, Pi.single_zero, map_zero])
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ z ∈ Finset.univ.filter (fun z => block z = x),
      ‖L (Pi.single z (W z))‖ ≤ M * K := by
    intro z hz
    exact (hL' z (Finset.mem_filter.mp hz).2 _).trans (mul_le_mul_of_nonneg_left (hb z) hM)
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hN (mul_nonneg hM hK)

/-- A move which changes the block `x` multiplies the tangent by at most `C²`. -/
theorem Tracked.move (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {x : Site R R} {K : ℝ} (hK : 0 ≤ K) {γ : ℝ → State X Y n} {W : X ⊕ Y → Amb n}
    (hγ : Tracked d x K γ W) (a : Attempt d.rules) :
    ∃ W', Tracked d x (K * C ^ 2) (fun t => (attemptMap a).symm (γ t)) W' := by
  have hC : 1 ≤ C := h.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hKC : K ≤ K * C ^ 2 := le_mul_of_one_le_right hK (one_le_pow₀ hC)
  obtain ⟨j, m⟩ := a
  cases m with
  | none => exact ⟨W, hγ.off, hγ.deriv, fun z => (hγ.bound z).trans hKC⟩
  | some mark =>
    set a : Attempt d.rules := ⟨j, some mark⟩ with ha
    have hoff : ∀ t z, d.blockOf z ≠ x →
        joinState ((attemptMap a).symm (γ t)) z = joinState ((attemptMap a).symm (γ 0)) z :=
      fun t z hz => symm_block h a (d.blockOf z) _ _
        (fun w hw => hγ.off t w (by rw [hw]; exact hz)) z rfl
    let F : X ⊕ Y → State X Y n → Amb n := fun z q =>
      (joinState (((d.rules j).map mark).symm q) z : Amb n)
    have hF : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (F z ∘ splitState))
        (ambientChart (splitState ⁻¹' Set.univ)) :=
      fun z => hs.maps j mark z _ (Or.inr rfl)
    have hd : ∀ z, HasDerivAt (fun t => amb ((attemptMap a).symm (γ t)) z)
        (fderiv ℝ (normalizedExtension (F z ∘ splitState)) (amb (γ 0)) W) 0 :=
      fun z => hasDerivAt_comp_curve isOpen_univ (hF z) hγ.deriv trivial
    let W' : X ⊕ Y → Amb n := fun z =>
      fderiv ℝ (normalizedExtension (F z ∘ splitState)) (amb (γ 0)) W
    refine ⟨W', hoff, hasDerivAt_pi.mpr hd, fun z => ?_⟩
    by_cases hz : d.blockOf z = x
    swap
    · have h0 : HasDerivAt (fun t => amb ((attemptMap a).symm (γ t)) z) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (amb ((attemptMap a).symm (γ 0)) z)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => congrArg Subtype.val (hoff t z hz))
      rw [show W' z = 0 from (hd z).unique h0, norm_zero]
      exact hK.trans hKC
    refine (clm_block_le (fderiv ℝ (normalizedExtension (F z ∘ splitState)) (amb (γ 0))) W
      d.blockOf x C K C hC0 hK (h.blockSize x) (fun w hw => hγ.zero_off hw) hγ.bound
      fun y _ w hw => ?_).trans_eq (by ring)
    have hb := (hs.mapBound 1 ![y] ![w] (γ 0) le_rfl (by norm_num)
      (by intro i; fin_cases i; simpa using hw) j mark z).2
    simp only [vectorJet, jet, iteratedFDeriv_one_apply, Matrix.cons_val_zero] at hb
    exact hb

/-- A list of inverse moves multiplies the tangent by `C²` for each move of the block. -/
theorem Tracked.list (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {x : Site R R} (L : List (Attempt d.rules)) {K : ℝ} (hK : 0 ≤ K)
    {γ : ℝ → State X Y n} {W : X ⊕ Y → Amb n} (hγ : Tracked d x K γ W) :
    ∃ W', Tracked d x (K * (C ^ 2) ^ L.countP (moves x)) (fun t => inv L (γ t)) W' := by
  induction L generalizing K γ W with
  | nil => exact ⟨W, by simpa [inv] using hγ⟩
  | cons a L ih =>
    by_cases ha : moves x a = true
    · obtain ⟨W₁, h₁⟩ := hγ.move h hs hK a
      obtain ⟨W', h'⟩ := ih (mul_nonneg hK (sq_nonneg C)) h₁
      refine ⟨W', ?_⟩
      rw [List.countP_cons_of_pos ha, pow_succ', ← mul_assoc]
      exact h'
    · have h₁ := hγ.still h a (Bool.not_eq_true _ ▸ ha)
      obtain ⟨W', h'⟩ := ih hK h₁
      refine ⟨W', ?_⟩
      rw [List.countP_cons_of_neg ha]
      exact h'

omit [DecidableEq X] [DecidableEq Y] in
theorem Tracked.list_still (h : RuleProperties d C P c₀ cPath) {x : Site R R}
    (L : List (Attempt d.rules)) (hL : ∀ a ∈ L, moves x a = false) {K : ℝ}
    {γ : ℝ → State X Y n} {W : X ⊕ Y → Amb n} (hγ : Tracked d x K γ W) :
    Tracked d x K (fun t => inv L (γ t)) W := by
  induction L generalizing γ with
  | nil => exact hγ
  | cons a L ih =>
    exact ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
      (hγ.still h a (hL a List.mem_cons_self))

/-! ### The energy -/

/-- The first derivative of the energy at `s` along the tangent `W`. -/
@[expose] noncomputable def dA (d : StepData X Y (Site R R) J n) (s : State X Y n)
    (W : X ⊕ Y → Amb n) : ℝ :=
  fderiv ℝ (normalizedExtension (d.energy ∘ splitState)) (amb s) W

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem jointJet_energy (s : State X Y n) (y : X ⊕ Y) (w : Amb n) :
    jointJet d.energy s ![y] ![w] =
      fderiv ℝ (normalizedExtension (d.energy ∘ splitState)) (amb s) (Pi.single y w) := by
  simp [jointJet, jet, iteratedFDeriv_one_apply]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem hasDerivAt_energy (h : RuleProperties d C P c₀ cPath) {x : Site R R} {K : ℝ}
    {γ : ℝ → State X Y n} {W : X ⊕ Y → Amb n} (hγ : Tracked d x K γ W)
    (h0 : γ 0 ∈ d.chart) : HasDerivAt (fun t => d.energy (γ t)) (dA d (γ 0) W) 0 :=
  hasDerivAt_comp_curve h.domains.1 h.energy.2 hγ.deriv h0

theorem abs_dA_le (h : RuleProperties d C P c₀ cPath) {α : ℝ} (hα : 0 ≤ α) {sStar : ℕ}
    (hi : Incoming d C P α sStar) {x : Site R R} {K : ℝ} (hK : 0 ≤ K)
    {γ : ℝ → State X Y n} {W : X ⊕ Y → Amb n} (hγ : Tracked d x K γ W)
    {s : State X Y n} (hs : s ∈ d.chart) : |dA d s W| ≤ C * (C * d.b ^ P * K) := by
  have hC0 : 0 ≤ C := zero_le_one.trans h.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans h.positive.2.1
  have hM : 0 ≤ C * d.b ^ P := mul_nonneg hC0 (pow_nonneg hb _)
  unfold dA
  rw [← Real.norm_eq_abs]
  refine clm_block_le _ W d.blockOf x _ K C hM hK (h.blockSize x)
    (fun w hw => hγ.zero_off hw) hγ.bound fun y _ w hw => ?_
  have hj := hi.bounds s hs 1 ![y] ![w] ⟨le_rfl, Or.inl (by norm_num)⟩
    (by intro i; fin_cases i; simpa using hw)
  rw [Real.norm_eq_abs, ← jointJet_energy]
  refine hj.trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr ?_))
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hα (Nat.cast_nonneg _))

/-- Two states which agree outside `A` have close derivatives far from `A`. -/
theorem abs_dA_sub_le (h : RuleProperties d C P c₀ cPath) {α : ℝ} {sStar : ℕ}
    (hi : Incoming d C P α sStar) {x : Site R R} {K : ℝ} (hK : 0 ≤ K)
    {γ : ℝ → State X Y n} {W : X ⊕ Y → Amb n} (hγ : Tracked d x K γ W)
    {s s' : State X Y n} (hs : s ∈ d.chart) (hs' : s' ∈ d.chart) (A : Finset (Site R R))
    (hag : ∀ z, d.blockOf z ∉ A → joinState s z = joinState s' z)
    (hx : x ∉ A) (l : ℕ) (hl : ∀ y ∈ ball x l, y ∉ A) :
    |dA d s' W - dA d s W| ≤ C * (C * d.b ^ P * Real.exp (-α * l) * K) := by
  have hC0 : 0 ≤ C := zero_le_one.trans h.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans h.positive.2.1
  have hM : 0 ≤ C * d.b ^ P * Real.exp (-α * l) :=
    mul_nonneg (mul_nonneg hC0 (pow_nonneg hb _)) (Real.exp_pos _).le
  unfold dA
  rw [← Real.norm_eq_abs, ← _root_.sub_apply]
  refine clm_block_le _ W d.blockOf x _ K C hM hK (h.blockSize x)
    (fun w hw => hγ.zero_off hw) hγ.bound fun y hy w hw => ?_
  have himg : Finset.univ.image (d.blockOf ∘ ![y]) = {x} := by
    ext o
    simp [hy, eq_comm]
  have hj := hi.jetAgreement s' hs' s hs 1 ![y] ![w] ⟨le_rfl, Or.inl (by norm_num)⟩
    (by intro i; fin_cases i; simpa using hw) 0 l
    (by
      intro z hz
      rw [himg, Finset.mem_singleton] at hz
      exact (hag z (hz ▸ hx)).symm)
    (by
      intro z hz
      have : d.blockOf (![y] 0) = x := by simpa using hy
      rw [this] at hz
      exact (hag z (hl _ hz)).symm)
  rw [_root_.sub_apply, Real.norm_eq_abs, ← jointJet_energy, ← jointJet_energy]
  exact hj

omit [NeZero R] in
theorem siteDist_le_of_mem_ball' [NeZero R] {x y : Site R R} {r : ℕ} (hy : y ∈ ball x r) :
    siteDist x y ≤ 2 * r := by
  rw [CompactPass.mem_ball_iff] at hy
  unfold siteMaxDist at hy
  unfold siteDist
  have := max_le_iff.mp hy
  omega

end SigmaModel.HistoryBirthScore
