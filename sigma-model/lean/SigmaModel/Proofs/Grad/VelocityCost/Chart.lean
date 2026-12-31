module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Compact.LocalCentres.Offsets
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Chart bounds, lattice paths and block sums
Lemmas for `GradVelocityCost.Stmt` (P2:L3326–3355, L3448–3451): on a chart the edge averages
are of order `τ`; a coarse difference is bounded by the edge average along a shortest path; this
bounds the signed pair form; and the block index of a legal grid is onto.
-/

public section

namespace SigmaModel.GradVelocityCost

open SigmaModel.Compact SigmaModel.Grad

/-- Two sites at distance one are the two ends of a bond, so their spins are close on a chart. -/
theorem norm_sub_le_of_dist_one {R n : ℕ} [NeZero R] {τ : ℝ} {V : Config (Site R R) n}
    (hV : V ∈ Compact.chart τ) {x y : Site R R} (h : siteDist x y = 1) :
    ‖(V y : Amb n) - V x‖ ≤ τ := by
  have hb (e : Bond R) : ‖(V e.1 : Amb n) - V e.tip‖ ≤ τ := le_of_lt (hV e)
  have unit (a : ZMod R) (ha : a.valMinAbs.natAbs = 1) : a = 1 ∨ a = -1 := by
    have hc := a.coe_valMinAbs
    rcases Int.natAbs_eq_iff.mp ha with h1 | h1
    · left
      rw [← hc, h1]
      simp
    · right
      rw [← hc, h1]
      simp
  have zero (a : ZMod R) (ha : a.valMinAbs.natAbs = 0) : a = 0 := by
    rwa [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at ha
  have key (μ : Fin 2) (hxy : x = y + step R R μ ∨ y = x + step R R μ) :
      ‖(V y : Amb n) - V x‖ ≤ τ := by
    rcases hxy with h | h
    · have := hb (y, μ)
      simp only [Bond.tip, ← h] at this
      exact this
    · have := hb (x, μ)
      simp only [Bond.tip, ← h] at this
      rw [norm_sub_rev]
      exact this
  unfold siteDist at h
  rcases Nat.eq_zero_or_pos (x.1 - y.1).valMinAbs.natAbs with h0 | h0
  · have h1 : x.1 = y.1 := sub_eq_zero.mp (zero _ h0)
    rcases unit (x.2 - y.2) (by omega) with h2 | h2
    · refine key 1 (.inl (Prod.ext ?_ ?_))
      · simp [step, h1]
      · change x.2 = y.2 + 1
        linear_combination h2
    · refine key 1 (.inr (Prod.ext ?_ ?_))
      · simp [step, h1]
      · change y.2 = x.2 + 1
        linear_combination -h2
  · have h1 : x.2 = y.2 := sub_eq_zero.mp (zero _ (by omega))
    rcases unit (x.1 - y.1) (by omega) with h2 | h2
    · refine key 0 (.inl (Prod.ext ?_ ?_))
      · change x.1 = y.1 + 1
        linear_combination h2
      · simp [step, h1]
    · refine key 0 (.inr (Prod.ext ?_ ?_))
      · change y.1 = x.1 + 1
        linear_combination -h2
      · simp [step, h1]

theorem edgeVariation_nonneg {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    (v : Site R R → E) (x : Site R R) : 0 ≤ edgeVariation v x :=
  Real.sqrt_nonneg _

theorem edgeAverage_nonneg {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    (α : ℝ) (v : Site R R → E) (x : Site R R) : 0 ≤ edgeAverage α v x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_nonneg _) (edgeVariation_nonneg v y)

/-- On the chart of size `τ` the edge averages are at most a constant times `τ`,
uniformly in the side. -/
theorem exists_edgeAverage_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R n : ℕ) [NeZero R] (τ : ℝ), 0 ≤ τ →
      ∀ V : Config (Site R R) n, V ∈ Compact.chart τ → ∀ x,
        edgeAverage α (Bg.ambientConfig V) x ≤ C * τ := by
  obtain ⟨B₁, hB₁, h₁⟩ := CompactLocalCentres.exp_siteDist_sum (a := 1) one_pos
  obtain ⟨Bα, hBα, hα'⟩ := CompactLocalCentres.exp_siteDist_sum hα
  set c := Real.sqrt (Real.exp 1 * B₁) with hc
  have hcpos : 0 < c := Real.sqrt_pos.mpr (mul_pos (Real.exp_pos _) (by linarith))
  refine ⟨Bα * c, mul_pos (by linarith) hcpos, fun R n _ τ hτ V hV x => ?_⟩
  have hev (y : Site R R) : edgeVariation (Bg.ambientConfig V) y ≤ c * τ := by
    have hs : (∑ z : Site R R, if siteDist y z = 1 then
        ‖Bg.ambientConfig V z - Bg.ambientConfig V y‖ ^ 2 else 0) ≤
        Real.exp 1 * B₁ * τ ^ 2 := by
      have ht (z : Site R R) : (if siteDist y z = 1 then
          ‖Bg.ambientConfig V z - Bg.ambientConfig V y‖ ^ 2 else 0) ≤
          Real.exp 1 * τ ^ 2 * Real.exp (-1 * siteDist y z) := by
        split_ifs with h
        · rw [h, mul_right_comm, ← Real.exp_add]
          norm_num
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_dist_one hV h) 2
        · positivity
      refine (Finset.sum_le_sum fun z _ => ht z).trans ?_
      rw [← Finset.mul_sum, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ R y) (Real.exp_nonneg _))
        (sq_nonneg _)
    refine (Real.sqrt_le_sqrt hs).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (Real.exp_nonneg _) (by linarith)), Real.sqrt_sq hτ, hc]
  calc edgeAverage α (Bg.ambientConfig V) x
      ≤ ∑ y, Real.exp (-α * siteDist x y) * (c * τ) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hev y) (Real.exp_nonneg _)
    _ = (∑ y, Real.exp (-α * siteDist x y)) * (c * τ) := (Finset.sum_mul ..).symm
    _ ≤ Bα * (c * τ) := mul_le_mul_of_nonneg_right (hα' R x) (mul_nonneg hcpos.le hτ)
    _ = Bα * c * τ := (mul_assoc ..).symm

/-- A coordinate at distance `k + 1` from zero has a unit step towards zero. Copied from
`Proofs/Hist/PatchMatch/Proof.lean` of this library, where it is private. -/
private theorem natAbs_step {R k : ℕ} [NeZero R] {a : ZMod R}
    (h : a.valMinAbs.natAbs = k + 1) :
    ∃ e : ZMod R, e.valMinAbs.natAbs = 1 ∧ (a - e).valMinAbs.natAbs = k := by
  obtain ⟨-, hs2, hs3⟩ := (ZMod.valMinAbs_spec a a.valMinAbs).mp rfl
  have hR : 2 ≤ R := by omega
  have h1 : (1 : ZMod R).valMinAbs.natAbs = 1 := by
    have : (1 : ZMod R).valMinAbs = 1 :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨by simp, by omega, by omega⟩
    rw [this]; rfl
  rcases lt_or_ge 0 a.valMinAbs with hp | hn
  · refine ⟨1, h1, ?_⟩
    have : (a - 1).valMinAbs = a.valMinAbs - 1 :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨by push_cast; simp, by omega, by omega⟩
    rw [this]; omega
  · refine ⟨-1, by rw [ZMod.natAbs_valMinAbs_neg]; exact h1, ?_⟩
    have : (a - -1).valMinAbs = a.valMinAbs + 1 :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨by push_cast; simp, by omega, by omega⟩
    rw [this]; omega

/-- Two sites at distance `k + 1` have a neighbour of the first at distance `k` from the
second. Copied from `Proofs/Hist/PatchMatch/Proof.lean` of this library, where it is private. -/
private theorem dist_step {R k : ℕ} [NeZero R] {x y : Site R R} (h : siteDist x y = k + 1) :
    ∃ z, siteDist x z = 1 ∧ siteDist z y = k := by
  unfold siteDist at h
  rcases Nat.eq_zero_or_pos (x.1 - y.1).valMinAbs.natAbs with h0 | h0
  · rw [h0, zero_add] at h
    obtain ⟨e, he, he'⟩ := natAbs_step h
    refine ⟨(x.1, x.2 - e), ?_, ?_⟩
    · simp [siteDist, he]
    · have : x.2 - e - y.2 = x.2 - y.2 - e := by ring
      simp only [siteDist, this, he', h0, zero_add]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    obtain ⟨e, he, he'⟩ := natAbs_step hj
    refine ⟨(x.1 - e, x.2), ?_, ?_⟩
    · simp [siteDist, he]
    · have : x.1 - e - y.1 = x.1 - y.1 - e := by ring
      simp only [siteDist, this, he']
      omega

/-- A difference is at most the sum of the edge variations on the ball strictly inside. -/
private theorem norm_sub_le_sum_ball {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    (v : Site R R → E) (x : Site R R) (r : ℕ) :
    ∀ y, siteDist x y = r →
      ‖v y - v x‖ ≤ ∑ z with siteDist x z < r, edgeVariation v z := by
  induction r with
  | zero =>
    intro y hy
    have h : x = y := by
      unfold siteDist at hy
      have h1 : (x.1 - y.1).valMinAbs.natAbs = 0 := by omega
      have h2 : (x.2 - y.2).valMinAbs.natAbs = 0 := by omega
      rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    simp [h]
  | succ r ih =>
    intro y hy
    obtain ⟨z, hz, hz'⟩ := dist_step
      (show siteDist y x = r + 1 by rw [SquareTorus.siteDist_comm]; exact hy)
    have hxz : siteDist x z = r := by rw [SquareTorus.siteDist_comm]; exact hz'
    have hzy : siteDist z y = 1 := by rw [SquareTorus.siteDist_comm]; exact hz
    have hstep : ‖v y - v z‖ ≤ edgeVariation v z := by
      refine Real.le_sqrt_of_sq_le ?_
      refine le_of_eq_of_le (by rw [ite_eq_left hzy]) (Finset.single_le_sum
        (f := fun w => if siteDist z w = 1 then ‖v w - v z‖ ^ 2 else 0)
        (fun w _ => by positivity) (Finset.mem_univ y))
    set S := Finset.univ.filter fun w => siteDist x w < r with hS
    have hzS : z ∉ S := by simp [hS, hxz]
    have hsub : insert z S ⊆ Finset.univ.filter fun w => siteDist x w < r + 1 := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hw with h | h
      · rw [h, hxz]
        omega
      · have := (Finset.mem_filter.mp h).2
        omega
    calc ‖v y - v x‖ ≤ ‖v y - v z‖ + ‖v z - v x‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ edgeVariation v z + ∑ w ∈ S, edgeVariation v w := add_le_add hstep (ih z hxz)
      _ = ∑ w ∈ insert z S, edgeVariation v w := (Finset.sum_insert hzS).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun w _ _ => edgeVariation_nonneg v w

/-- Path estimate (P2:L3333): a difference is at most the edge average at one end, times the
exponential of the distance. -/
theorem norm_sub_le_edgeAverage {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα : 0 ≤ α) (v : Site R R → E) (x y : Site R R) :
    ‖v y - v x‖ ≤ Real.exp (α * siteDist x y) * edgeAverage α v x := by
  refine (norm_sub_le_sum_ball v x _ y rfl).trans ?_
  rw [edgeAverage, Finset.mul_sum]
  refine (Finset.sum_le_sum fun z hz => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun z => siteDist x z < siteDist x y) _) fun z _ _ =>
        mul_nonneg (Real.exp_nonneg _)
          (mul_nonneg (Real.exp_nonneg _) (edgeVariation_nonneg v z)))
  rw [← mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_left (edgeVariation_nonneg v z) (Real.one_le_exp ?_)
  have h : (siteDist x z : ℝ) ≤ siteDist x y := by
    exact_mod_cast le_of_lt (Finset.mem_filter.mp hz).2
  nlinarith

theorem area_nonneg {n : ℕ} (u s : Amb n) : 0 ≤ area u s := by
  have h := abs_real_inner_le_norm u s
  have := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at this
  unfold area
  linarith

theorem area_le {n : ℕ} (u s : Amb n) : area u s ≤ ‖u‖ ^ 2 * ‖s‖ ^ 2 := by
  unfold area
  linarith [sq_nonneg (inner ℝ u s)]

/-- The signed pair form is bounded by the squared edge averages (P2:L3449). -/
theorem abs_pairForm_le {R n : ℕ} [NeZero R] {α a B : ℝ} (hα : 0 ≤ α) (hαa : 2 * α ≤ a)
    (W : Matrix (Site R R) (Site R R) ℝ)
    (hW : ∀ x, ∑ y, Real.exp (a * siteDist x y) * |W x y| ≤ B)
    (V : Config (Site R R) n) (w : Site R R → Amb n) :
    |pairForm W V w| ≤
      B / 2 * ∑ x, ‖w x‖ ^ 2 * edgeAverage α (Bg.ambientConfig V) x ^ 2 := by
  set t := fun x => edgeAverage α (Bg.ambientConfig V) x with ht
  have hterm (x y : Site R R) : |W x y * area (w x) ((V y : Amb n) - (V x : Amb n))| ≤
      ‖w x‖ ^ 2 * t x ^ 2 * (Real.exp (a * siteDist x y) * |W x y|) := by
    rw [abs_mul, abs_of_nonneg (area_nonneg _ _)]
    have h1 := norm_sub_le_edgeAverage hα (Bg.ambientConfig V) x y
    have h2 : ‖(V y : Amb n) - (V x : Amb n)‖ ^ 2 ≤
        Real.exp (a * siteDist x y) * t x ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right hαa (Nat.cast_nonneg (α := ℝ) (siteDist x y))
      push_cast
      linarith
    calc |W x y| * area (w x) ((V y : Amb n) - (V x : Amb n))
        ≤ |W x y| * (‖w x‖ ^ 2 * (Real.exp (a * siteDist x y) * t x ^ 2)) :=
          mul_le_mul_of_nonneg_left
            ((area_le _ _).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (abs_nonneg _)
      _ = _ := by ring
  have hsum : |∑ x, ∑ y, W x y * area (w x) ((V y : Amb n) - (V x : Amb n))| ≤
      B * ∑ x, ‖w x‖ ^ 2 * t x ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun y _ => hterm x y).trans ?_)
    rw [← Finset.mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hW x) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold pairForm
  rw [abs_div, abs_two]
  linarith

/-- Every block of a legal grid contains its corner. -/
theorem index_surjective (g : Grid) (hg : g.Legal) : Function.Surjective g.index := by
  intro Y
  obtain ⟨_, hL, hle, _, hr⟩ := hg
  have hL0 : 0 < g.L := by omega
  have hstrict := CompactLocalCentres.axisStart_strict (r := g.remainder) hL0
  have htop : axisStart g.L g.remainder g.coarse = g.fine := by
    unfold axisStart
    rw [min_eq_right hr]
    unfold Grid.remainder
    omega
  have key (y : ZMod g.coarse) :
      ((axisIndex g.L g.remainder
        (axisStart g.L g.remainder y.val : ZMod g.fine).val : ℕ) : ZMod g.coarse) = y := by
    have hlt : axisStart g.L g.remainder y.val < g.fine := htop ▸ hstrict (ZMod.val_lt y)
    rw [ZMod.val_natCast_of_lt hlt, CompactLocalCentres.axisIndex_of_interval hL0 le_rfl
      (hstrict (Nat.lt_succ_self _)), ZMod.natCast_zmod_val]
  exact ⟨((axisStart g.L g.remainder Y.1.val : ZMod g.fine),
    (axisStart g.L g.remainder Y.2.val : ZMod g.fine)), Prod.ext (key Y.1) (key Y.2)⟩

/-- A sum over blocks is at most the sum over their sites. -/
theorem sum_le_sum_index (g : Grid) (hg : g.Legal) (f : g.Y → ℝ) (hf : ∀ Y, 0 ≤ f Y) :
    ∑ Y, f Y ≤ ∑ x, f (g.index x) := by
  rw [← Finset.sum_fiberwise Finset.univ g.index (fun x => f (g.index x))]
  refine Finset.sum_le_sum fun Y _ => ?_
  obtain ⟨x, hx⟩ := index_surjective g hg Y
  refine le_of_eq_of_le (by rw [hx]) (Finset.single_le_sum
    (f := fun x => f (g.index x)) (fun x _ => hf _) ?_)
  simp [hx]

/-- A sum over sites of a block function is at most the largest block size times the sum. -/
theorem sum_index_le (g : Grid) (hg : g.Legal) (f : g.Y → ℝ) (hf : ∀ Y, 0 ≤ f Y) :
    ∑ x, f (g.index x) ≤ ((g.L : ℝ) + 1) ^ 2 * ∑ Y, f Y := by
  rw [← Finset.sum_fiberwise Finset.univ g.index (fun x => f (g.index x)), Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f Y)
    (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf Y)
  exact_mod_cast CompactMargins.block_card g hg Y

end SigmaModel.GradVelocityCost
