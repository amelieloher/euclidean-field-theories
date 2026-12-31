module

public import SigmaModel.Proofs.Cal.CancelRecursion.Level
public import SigmaModel.Proofs.Cal.CancelRecursion.Test

/-!
# One step of the recursion of `CalCancelRecursion`
Averaging a test family over the block of weights `W` and the residual law keeps the properties
of the family and makes it `C¹` on the good patch fields (P2:L4891–4902).
-/

public section

open MeasureTheory Set

namespace SigmaModel.CalCancelRecursion

open Compact

variable {n l : ℕ}

/-- A test family which is also `C¹` in the ambient field near the good patch fields. -/
structure Nice {R : ℕ} [NeZero R] (m : ℕ) (ε B : ℝ) (τr : Bool)
    (f : Site R R → Config (Site R R) n → Tensor n l) : Prop extends Test m B τr f where
  smooth : ∀ x, ContDiffOn ℝ 1 (normalizedExtension (f x))
    (ambientChart (Near m (4 * ε) x))

/-- The weights of an average over blocks and the blocks left free by the laws. -/
structure Blocks (g : Grid) (m : ℕ) (τr : Bool) (W : g.Y → g.X → ℝ)
    (Bs : g.Y → Finset g.Y) : Prop where
  nonneg : ∀ y x, 0 ≤ W y x
  sum : ∀ y, ∑ x, W y x = 1
  free : ∀ y x, W y x ≠ 0 → ∀ z ∈ Compact.ball x m, g.index z ∈ Bs y
  trans : τr = true → ∀ a y x, W (y + a) (x + shift g a) = W y x
  set_trans : ∀ a y, Bs (y + a) = Finset.univ.filter fun Y => Y + -a ∈ Bs y

/-- The average of the tests `G` over the weights and the residual law at the retracted field. -/
@[expose] noncomputable def step {g : Grid} (A : HistoryRegularIntegral.RegularData g n) (m : ℕ)
    (ε : ℝ) (W : g.Y → g.X → ℝ) (Bs : g.Y → Finset g.Y)
    (G : g.X → Config g.X n → Tensor n l) (y : g.Y) (V : Config g.Y n) : Tensor n l := by
  classical
  exact if V ∈ Near m (4 * ε) y then
    ∑ x, W y x • avg A (Bs y) (fun z => V (ret m y z)) (G x) else 0

theorem step_of_mem {g : Grid} {A : HistoryRegularIntegral.RegularData g n} {m : ℕ} {ε : ℝ}
    {W : g.Y → g.X → ℝ} {Bs : g.Y → Finset g.Y} {G : g.X → Config g.X n → Tensor n l} {y : g.Y}
    {V : Config g.Y n} (hV : V ∈ Near m (4 * ε) y) :
    step A m ε W Bs G y V = ∑ x, W y x • avg A (Bs y) (fun z => V (ret m y z)) (G x) := by
  unfold step
  exact ite_eq_left hV

theorem step_of_notMem {g : Grid} {A : HistoryRegularIntegral.RegularData g n} {m : ℕ} {ε : ℝ}
    {W : g.Y → g.X → ℝ} {Bs : g.Y → Finset g.Y} {G : g.X → Config g.X n → Tensor n l} {y : g.Y}
    {V : Config g.Y n} (hV : V ∉ Near m (4 * ε) y) : step A m ε W Bs G y V = 0 := by
  unfold step
  exact ite_eq_right hV

/-- The data of a step together with the sizes of the patch. -/
structure Sizes {g : Grid} (A : HistoryRegularIntegral.RegularData g n) (m : ℕ) (ε : ℝ) :
    Prop where
  good : Good A
  eps : 4 * ε < A.ρ
  eps_pos : 0 < ε
  three : 3 ≤ g.coarse
  fit : 4 * m ≤ g.coarse

section Step

variable {g : Grid} {A : HistoryRegularIntegral.RegularData g n} {m : ℕ} {ε B : ℝ} {τr : Bool}
  {W : g.Y → g.X → ℝ} {Bs : g.Y → Finset g.Y} {G : g.X → Config g.X n → Tensor n l}

/-- The retracted coarse field is in the chart of the centres. -/
theorem retracted_mem (h : Sizes A m ε) {y : g.Y} {V : Config g.Y n}
    (hV : V ∈ Near m (4 * ε) y) : (fun z => V (ret m y z)) ∈ chart A.ρ := by
  intro e
  rcases chord_ret h.three h.fit y V e with h0 | ⟨e', h1, h2, h3⟩
  · rw [h0]
    linarith [h.eps, h.eps_pos]
  · rw [h3]
    exact (hV e' h1 h2).trans h.eps

/-- A test sees only the free blocks. -/
theorem merge_fix (hG : Test m B τr G) (hW : Blocks g m τr W Bs) {y : g.Y} {x : g.X}
    (hx : W y x ≠ 0) (V : Config g.Y n) (q : Config g.X n) :
    G x (merge A (Bs y) V q) = G x q := by
  refine hG.loc x _ _ fun z hz => ?_
  exact ite_eq_left (hW.free y x hx z hz)

theorem step_smooth (h : Sizes A m ε) (hG : Test m B τr G)
    (hW : Blocks g m τr W Bs) (y : g.Y) :
    ContDiffOn ℝ 1 (normalizedExtension (step A m ε W Bs G y))
      (ambientChart (Near m (4 * ε) y)) := by
  have key : ContDiffOn ℝ 1 (fun v : g.Y → Amb n => ∑ x, W y x •
      normalizedExtension (fun V : Config g.Y n => avg A (Bs y) (fun z => V (ret m y z)) (G x)) v)
      (ambientChart (Near m (4 * ε) y)) := by
    refine ContDiffOn.sum fun x _ => ?_
    by_cases hx : W y x = 0
    · simp only [hx, zero_smul]
      exact contDiffOn_const
    exact (avg_comp_smooth h.good (Bs y) (hG.meas x).stronglyMeasurable (hG.bound x)
      (merge_fix (A := A) hG hW hx) (ret m y) _ fun V hV => retracted_mem h hV).const_smul _
  refine key.congr fun v hv => ?_
  rw [CompactMinimumTools.normalizedExtension_apply _ _ hv.choose, step_of_mem hv.choose_spec]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [CompactMinimumTools.normalizedExtension_apply _ _ hv.choose]

theorem step_meas (h : Sizes A m ε) (hG : Test m B τr G) (hW : Blocks g m τr W Bs) (y : g.Y) :
    Measurable (step A m ε W Bs G y) := by
  classical
  have : NeZero g.coarse := g.coarse_pos
  have hcont : ContinuousOn (step A m ε W Bs G y) (Near m (4 * ε) y) := by
    have hc : Continuous fun (V : Config g.Y n) (z : g.Y) => (V z : Amb n) :=
      continuous_pi fun z => continuous_subtype_val.comp (continuous_apply z)
    refine ((step_smooth h hG hW y).continuousOn.comp hc.continuousOn fun V hV =>
      CompactMinimumTools.chart_ambient_coe _ hV).congr fun V _ => ?_
    exact (CompactMinimumTools.normalizedExtension_coe _ V).symm
  have he : step A m ε W Bs G y =
      (Near m (4 * ε) y).piecewise (step A m ε W Bs G y) fun _ => 0 := by
    funext V
    by_cases hV : V ∈ Near m (4 * ε) y
    · rw [piecewise_eq_of_mem _ _ _ hV]
    · rw [piecewise_eq_of_notMem _ _ _ hV, step_of_notMem hV]
  rw [he]
  exact hcont.measurable_piecewise continuousOn_const (isOpen_near _ _ _).measurableSet

theorem step_bound (h : Sizes A m ε) (hB : 0 ≤ B) (hG : Test m B τr G)
    (hW : Blocks g m τr W Bs) (y : g.Y) (V : Config g.Y n) : ‖step A m ε W Bs G y V‖ ≤ B := by
  by_cases hV : V ∈ Near m (4 * ε) y
  swap
  · rw [step_of_notMem hV, norm_zero]
    exact hB
  rw [step_of_mem hV]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ x, W y x * B := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hW.nonneg y x)]
        exact mul_le_mul_of_nonneg_left
          (norm_avg_le h.good (Bs y) (retracted_mem h hV) (hG.bound x)) (hW.nonneg y x)
    _ = B := by rw [← Finset.sum_mul, hW.sum, one_mul]

theorem step_loc (h : Sizes A m ε) (y : g.Y) (V V' : Config g.Y n)
    (hV : EqOn V V' (Compact.ball y m)) : step A m ε W Bs G y V = step A m ε W Bs G y V' := by
  have : NeZero g.coarse := g.coarse_pos
  have hr : (fun z => V (ret m y z)) = fun z => V' (ret m y z) :=
    funext fun z => hV (ret_mem h.three h.fit y z)
  have hc : V ∈ Near m (4 * ε) y ↔ V' ∈ Near m (4 * ε) y := by
    refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
    unfold chord
    rw [hV h1, hV h2]
  by_cases hm : V ∈ Near m (4 * ε) y
  · rw [step_of_mem hm, step_of_mem (hc.1 hm), hr]
  · rw [step_of_notMem hm, step_of_notMem fun h' => hm (hc.2 h')]

theorem step_sym (h : Sizes A m ε) (hG : Test m B τr G) (y : g.Y) (V : Config g.Y n) :
    step A m ε W Bs G y V ∈ symTraceless n l := by
  by_cases hV : V ∈ Near m (4 * ε) y
  swap
  · rw [step_of_notMem hV]
    exact zero_mem _
  rw [step_of_mem hV]
  refine sum_mem fun x _ => Submodule.smul_mem _ _ ?_
  exact avg_mem h.good (Bs y) (retracted_mem h hV) (symTraceless n l)
    (symTraceless n l).starProjection
    (fun T => (Submodule.starProjection_eq_self_iff).symm) (hG.meas x).stronglyMeasurable
    (hG.bound x) (measurable_merge _ _ _) (hG.sym x)

theorem step_rot (h : Sizes A m ε) (hG : Test m B τr G) (y : g.Y) (V : Config g.Y n)
    (u : Amb n ≃ₗᵢ[ℝ] Amb n) :
    step A m ε W Bs G y (rotConfig u V) = Bg.tensorRot u (step A m ε W Bs G y V) := by
  have hc : rotConfig u V ∈ Near m (4 * ε) y ↔ V ∈ Near m (4 * ε) y := by
    simp only [Near, mem_ofPred_eq, chord_rot]
  rw [← rotL_apply]
  by_cases hV : V ∈ Near m (4 * ε) y
  swap
  · rw [step_of_notMem hV, step_of_notMem fun h' => hV (hc.1 h'), map_zero]
  rw [step_of_mem hV, step_of_mem (hc.2 hV), map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hV' := retracted_mem h hV
  have hrot : (fun z => rotConfig u V (ret m y z)) = rotConfig u (fun z => V (ret m y z)) := rfl
  have hq : (fun q => G x (rotConfig u q)) = fun q => rotL u (G x q) :=
    funext fun q => hG.rot x q u
  rw [map_smul, hrot, avg_rot h.good (Bs y) u hV', hq,
    avg_map h.good (Bs y) hV' (rotL u) (hG.meas x).stronglyMeasurable (hG.bound x)
      (measurable_merge _ _ _)]

theorem step_trans (h : Sizes A m ε) (hτ : τr = true) (hG : Test m B τr G)
    (hW : Blocks g m τr W Bs) (y a : g.Y) (V : Config g.Y n) :
    step A m ε W Bs G (y + a) (fun z => V (z - a)) = step A m ε W Bs G y V := by
  have : NeZero g.coarse := g.coarse_pos
  have : NeZero g.fine := g.fine_pos
  have hc : (fun z => V (z - a)) ∈ Near m (4 * ε) (y + a) ↔ V ∈ Near m (4 * ε) y :=
    forall_patch_translate (fun t => t < 4 * ε) m y a V
  by_cases hV : V ∈ Near m (4 * ε) y
  swap
  · rw [step_of_notMem hV, step_of_notMem fun h' => hV (hc.1 h')]
  rw [step_of_mem hV, step_of_mem (hc.2 hV),
    ← Equiv.sum_comp (Equiv.addRight (shift g a)) fun x => W (y + a) x •
      avg A (Bs (y + a)) (fun z => V (ret m (y + a) z - a)) (G x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hret : (fun z => V (ret m (y + a) z - a)) = fun Y => V (ret m y (Y + -a)) := by
    funext z
    rw [ret_add, add_sub_cancel_right, ← sub_eq_add_neg]
  have htest : (fun q : Config g.X n => G (x + shift g a) fun z => q (z + shift g (-a))) =
      G x := by
    funext q
    rw [shift_neg h.good.legal h.good.regular]
    simp only [← sub_eq_add_neg]
    exact hG.trans hτ x (shift g a) q
  have ht := avg_translate h.good (Bs y) (-a) (retracted_mem h hV) (G (x + shift g a))
  rw [← hW.set_trans, htest] at ht
  change W (y + a) (x + shift g a) •
    avg A (Bs (y + a)) (fun z => V (ret m (y + a) z - a)) (G (x + shift g a)) = _
  rw [hW.trans hτ, hret, ht]

/-- A step turns a test family on the fine grid into a smooth one on the coarse grid. -/
theorem nice_step (h : Sizes A m ε) (hB : 0 ≤ B) (hG : Test m B τr G)
    (hW : Blocks g m τr W Bs) : Nice m ε B τr (step A m ε W Bs G) where
  meas := step_meas h hG hW
  bound := step_bound h hB hG hW
  loc := step_loc h
  sym := step_sym h hG
  rot := step_rot h hG
  trans hτ := step_trans h hτ hG hW
  smooth := step_smooth h hG hW

end Step

end SigmaModel.CalCancelRecursion
