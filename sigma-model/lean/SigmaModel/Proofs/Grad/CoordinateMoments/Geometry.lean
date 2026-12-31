module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Statements.Bg.Sphere.Basic
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry

/-!
# GradCoordinateMoments: paths, edge averages and block distances
P2:L3075–3078, L3114, L3139, L3182. A difference along a lattice path, the edge average on a
chart, its change under a shift, and block distances in units of the block side.
-/

public section

namespace SigmaModel.GradCoordinateMoments

open SigmaModel.Compact SigmaModel.Grad Finset
open SigmaModel.Bg (reduceSite)

variable {R n : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]

omit [NeZero R] in
private theorem walk_axis (v : Site R R → E) (x₀ : Site R R) (s : Lattice) (B : ℝ) (m : ℕ)
    (hs : (s 0).natAbs + (s 1).natAbs ≤ 1)
    (h : ∀ k < m, ∀ b : Site R R, let a := x₀ + reduceSite R R ((k : ℤ) • s)
      siteDist a b ≤ 1 → ‖v b - v a‖ ≤ B) :
    ‖v (x₀ + reduceSite R R ((m : ℤ) • s)) - v x₀‖ ≤ m * B := by
  have hsum := dist_le_range_sum_of_dist_le
    (f := fun k : ℕ => v (x₀ + reduceSite R R ((k : ℤ) • s))) (d := fun _ => B) m
    (fun {k} hk => by
      rw [dist_comm, dist_eq_norm]
      refine h k hk _ ?_
      refine (Bg.PathGeometry.dist_le_of_reduce _ _ s ?_).trans hs
      have e : (((k + 1 : ℕ) : ℤ)) • s = (k : ℤ) • s + s := by
        push_cast
        rw [add_smul, one_smul]
      rw [e]
      have r : reduceSite R R ((k : ℤ) • s + s) =
          reduceSite R R ((k : ℤ) • s) + reduceSite R R s := by
        refine Prod.ext ?_ ?_ <;> simp [reduceSite]
      rw [r]
      abel)
  have h0 : reduceSite R R (((0 : ℕ) : ℤ) • s) = 0 := by
    refine Prod.ext ?_ ?_ <;> simp [reduceSite]
  rw [dist_comm, dist_eq_norm, h0, add_zero, sum_const, card_range, nsmul_eq_mul] at hsum
  exact hsum

omit [NeZero R] in
/-- A difference is at most the distance times a bound for the unit steps near the start. -/
theorem norm_sub_le_walk (v : Site R R → E) (x y : Site R R) (B : ℝ)
    (h : ∀ a b : Site R R, siteDist a b ≤ 1 → siteDist x a ≤ siteDist x y → ‖v b - v a‖ ≤ B) :
    ‖v y - v x‖ ≤ siteDist x y * B := by
  set m : ℤ := (y.1 - x.1).valMinAbs with hm
  set l : ℤ := (y.2 - x.2).valMinAbs with hl
  have hd : siteDist x y = m.natAbs + l.natAbs := by
    rw [hm, hl, Bg.PathGeometry.dist_comm]
    rfl
  set x₁ : Site R R := x + reduceSite R R ((m.natAbs : ℤ) • ![m.sign, 0]) with hx₁
  have hx₁' : x₁ = (y.1, x.2) := by
    have e : (m.natAbs : ℤ) * m.sign = m := by rw [mul_comm, Int.sign_mul_natAbs]
    refine Prod.ext ?_ ?_
    · change x.1 + (((m.natAbs : ℤ) * m.sign : ℤ) : ZMod R) = y.1
      rw [e, hm, ZMod.coe_valMinAbs]
      abel
    · simp [hx₁, reduceSite]
  have hy : x₁ + reduceSite R R ((l.natAbs : ℤ) • ![0, l.sign]) = y := by
    have e : (l.natAbs : ℤ) * l.sign = l := by rw [mul_comm, Int.sign_mul_natAbs]
    rw [hx₁']
    refine Prod.ext ?_ ?_
    · simp [reduceSite]
    · change x.2 + (((l.natAbs : ℤ) * l.sign : ℤ) : ZMod R) = y.2
      rw [e, hl, ZMod.coe_valMinAbs]
      abel
  have hsign (a : ℤ) : a.sign.natAbs ≤ 1 := by
    rw [Int.natAbs_sign]
    split <;> omega
  have near (a : Site R R) (v' : Lattice) (hv : reduceSite R R v' = a - x)
      (hle : (v' 0).natAbs + (v' 1).natAbs ≤ siteDist x y) : siteDist x a ≤ siteDist x y :=
    (Bg.PathGeometry.dist_le_of_reduce _ _ v' hv).trans hle
  have h1 : ‖v x₁ - v x‖ ≤ m.natAbs * B := by
    refine walk_axis v x ![m.sign, 0] B m.natAbs (by simpa using hsign m) fun k hk b => ?_
    intro a hab
    refine h a b hab (near a ((k : ℤ) • ![m.sign, 0]) (by simp [a]) ?_)
    have : (k : ℤ).natAbs * m.sign.natAbs ≤ k * 1 :=
      Nat.mul_le_mul (Int.natAbs_natCast _).le (hsign m)
    rw [hd]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, Int.natAbs_zero, add_zero, Int.natAbs_mul]
    omega
  have h2 : ‖v y - v x₁‖ ≤ l.natAbs * B := by
    rw [← hy]
    refine walk_axis v x₁ ![0, l.sign] B l.natAbs (by simpa using hsign l) fun k hk b => ?_
    intro a hab
    refine h a b hab (near a ((m.natAbs : ℤ) • ![m.sign, 0] + (k : ℤ) • ![0, l.sign]) ?_ ?_)
    · have r (p q : Lattice) : reduceSite R R (p + q) = reduceSite R R p + reduceSite R R q := by
        refine Prod.ext ?_ ?_ <;> simp [reduceSite]
      rw [r]
      simp only [a, hx₁]
      abel
    · have h3 : (m.natAbs : ℤ).natAbs * m.sign.natAbs ≤ m.natAbs * 1 :=
        Nat.mul_le_mul (Int.natAbs_natCast _).le (hsign m)
      have h4 : (k : ℤ).natAbs * l.sign.natAbs ≤ k * 1 :=
        Nat.mul_le_mul (Int.natAbs_natCast _).le (hsign l)
      rw [hd]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add,
        Int.natAbs_mul]
      omega
  calc ‖v y - v x‖ ≤ ‖v y - v x₁‖ + ‖v x₁ - v x‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ l.natAbs * B + m.natAbs * B := add_le_add h2 h1
    _ = siteDist x y * B := by
      rw [hd]
      push_cast
      ring

omit [NeZero R] in
/-- Two spins of a chart at distance at most one are close. -/
theorem norm_sub_le_of_chart {τ : ℝ} (hτ : 0 ≤ τ) {V : Config (Site R R) n}
    (hV : V ∈ Compact.chart τ) (x y : Site R R) (h : siteDist x y ≤ 1) :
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
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · rw [(Bg.PathGeometry.dist_zero_iff x y).mp h, sub_self, norm_zero]
    exact hτ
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

theorem edgeAverage_nonneg (α : ℝ) (v : Site R R → E) (x : Site R R) : 0 ≤ edgeAverage α v x :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)

/-- A unit difference is bounded by the edge variation. -/
theorem norm_sub_le_edgeVariation (v : Site R R → E) (a b : Site R R) (h : siteDist a b ≤ 1) :
    ‖v b - v a‖ ≤ edgeVariation v a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · rw [(Bg.PathGeometry.dist_zero_iff a b).mp h, sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  refine le_of_eq_of_le (by rw [ite_eq_left h]) (single_le_sum
    (f := fun w => if siteDist a w = 1 then ‖v w - v a‖ ^ 2 else 0)
    (fun w _ => by positivity) (mem_univ b))

/-- A difference is at most the distance times the edge average at one end, times the
exponential of the distance (P2:L3114). -/
theorem norm_sub_le_edgeAverage {α : ℝ} (hα : 0 ≤ α) (v : Site R R → E) (x y : Site R R) :
    ‖v y - v x‖ ≤ siteDist x y * (Real.exp (α * siteDist x y) * edgeAverage α v x) := by
  refine norm_sub_le_walk v x y _ fun a b hab ha => ?_
  refine (norm_sub_le_edgeVariation v a b hab).trans ?_
  have h1 : Real.exp (-α * siteDist x a) * edgeVariation v a ≤ edgeAverage α v x :=
    single_le_sum (f := fun z => Real.exp (-α * siteDist x z) * edgeVariation v z)
      (fun z _ => mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)) (mem_univ a)
  have h2 : (1 : ℝ) ≤ Real.exp (α * siteDist x y) * Real.exp (-α * siteDist x a) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h : (siteDist x a : ℝ) ≤ siteDist x y := by exact_mod_cast ha
    nlinarith
  calc edgeVariation v a
      ≤ Real.exp (α * siteDist x y) * Real.exp (-α * siteDist x a) * edgeVariation v a :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) h2
    _ ≤ Real.exp (α * siteDist x y) * edgeAverage α v x := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)

/-- The edge average changes at most by the exponential of the shift (P2:L3126). -/
theorem edgeAverage_shift {α : ℝ} (hα : 0 ≤ α) (v : Site R R → E) (x y : Site R R) :
    edgeAverage α v y ≤ Real.exp (α * siteDist x y) * edgeAverage α v x := by
  unfold edgeAverage
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have h : (siteDist x z : ℝ) ≤ siteDist x y + siteDist y z := by
    exact_mod_cast Bg.PathGeometry.dist_triangle x y z
  nlinarith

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
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_chart hτ hV y z h.le) 2
        · positivity
      refine (sum_le_sum fun z _ => ht z).trans ?_
      rw [← mul_sum, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ R y) (Real.exp_nonneg _))
        (sq_nonneg _)
    refine (Real.sqrt_le_sqrt hs).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (Real.exp_nonneg _) (by linarith)), Real.sqrt_sq hτ, hc]
  calc edgeAverage α (Bg.ambientConfig V) x
      ≤ ∑ y, Real.exp (-α * siteDist x y) * (c * τ) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hev y) (Real.exp_nonneg _)
    _ = (∑ y, Real.exp (-α * siteDist x y)) * (c * τ) := (sum_mul ..).symm
    _ ≤ Bα * (c * τ) := mul_le_mul_of_nonneg_right (hα' R x) (mul_nonneg hcpos.le hτ)
    _ = Bα * c * τ := (mul_assoc ..).symm

/-- Block distance in units of the block side. -/
theorem index_dist_le (g : Grid) (hg : g.Legal) (x y : g.X) :
    (siteDist (g.index x) (g.index y) : ℝ) ≤ siteDist x y / g.L + 2 := by
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (by omega : 0 < g.L)
  have h := Pred.Distance.finite_index_dist g hg x y
  have h' : (siteDist (g.index x) (g.index y) : ℝ) - 2 ≤ siteDist x y / g.L :=
    (le_div_iff₀' hL).mpr h
  linarith

end SigmaModel.GradCoordinateMoments
