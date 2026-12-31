module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Weights
public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Stiff.Taylor.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-!
# Coarse differences in terms of the local coarse energy, P2:L5465–5477
Target: `TiltGrowthVariance`.

The local energy `sum_Z exp(-a d(Y,Z)) e_Z(V)^2` controls the differences of the coarse spins,
the differences of the predictions at neighbouring fine sites and the chord majorant.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff

variable {n R : ℕ} [NeZero R]

/-- The local coarse energy at rate `a`. -/
@[expose] noncomputable def energy (a : ℝ) (V : Site R R → Amb n) (Y : Site R R) : ℝ :=
  ∑ Z, Real.exp (-a * siteDist Y Z) * edgeVariation V Z ^ 2

theorem energy_nonneg (a : ℝ) (V : Site R R → Amb n) (Y : Site R R) : 0 ≤ energy a V Y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

theorem energy_anti {a b : ℝ} (h : a ≤ b) (V : Site R R → Amb n) (Y : Site R R) :
    energy b V Y ≤ energy a V Y := by
  refine Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine Real.exp_le_exp.mpr ?_
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)

theorem norm_sub_le_edgeVariation (V : Site R R → Amb n) (z a : Site R R)
    (h : siteDist z a ≤ 1) : ‖V a - V z‖ ≤ edgeVariation V z := by
  have h0 : 0 ≤ edgeVariation V z := Real.sqrt_nonneg _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · rw [(Bg.PathGeometry.dist_zero_iff z a).mp h, sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  · unfold edgeVariation
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.single_le_sum (f := fun y => if siteDist z y = 1 then ‖V y - V z‖ ^ 2 else 0)
      (fun y _ => by split <;> positivity) (Finset.mem_univ a)
    simpa [h] using this

/-- One edge variation is controlled by the energy at its distance. -/
theorem edgeVariation_le {a : ℝ} (ha : 0 ≤ a) (V : Site R R → Amb n) (Y Z : Site R R) (N : ℕ)
    (h : siteDist Y Z ≤ N) :
    edgeVariation V Z ≤ Real.sqrt (Real.exp (a * N) * energy a V Y) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : Real.exp (-a * siteDist Y Z) * edgeVariation V Z ^ 2 ≤ energy a V Y :=
    Finset.single_le_sum (f := fun Z => Real.exp (-a * siteDist Y Z) * edgeVariation V Z ^ 2)
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (Finset.mem_univ Z)
  have h2 : 1 ≤ Real.exp (a * N) * Real.exp (-a * siteDist Y Z) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : (siteDist Y Z : ℝ) ≤ N := by exact_mod_cast h
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (edgeVariation V Z))
  rw [one_mul, mul_assoc] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))

/-- The difference of two coarse spins along a shortest path. -/
theorem norm_sub_le_energy {a : ℝ} (ha : 0 ≤ a) (V : Site R R → Amb n)
    (Y Y' : Site R R) :
    ‖V Y' - V Y‖ ≤ siteDist Y Y' *
      Real.sqrt (Real.exp (a * siteDist Y Y') * energy a V Y) := by
  set N := siteDist Y Y' with hN
  set M := Real.sqrt (Real.exp (a * N) * energy a V Y) with hM
  have hlen : (Bg.coordinatePath (Bg.centeredSite (Y' - Y))).length = N :=
    Bg.PathGeometry.path_length Y Y'
  have key : ∀ k ≤ N, ‖V (Bg.PathGeometry.pathVertex Y Y' k) - V Y‖ ≤ k * M := by
    intro k
    induction k with
    | zero => simp [Bg.PathGeometry.vertex_zero]
    | succ k ih =>
      intro hk
      set p := Bg.PathGeometry.pathVertex Y Y' k with hp
      set p' := Bg.PathGeometry.pathVertex Y Y' (k + 1) with hp'
      have hb := Bg.PathGeometry.bond_vertices Y Y' ⟨k, by omega⟩
      have hstep : siteDist p p' ≤ 1 := by
        simp only at hb
        split at hb
        · rw [hp, hp', ← hb.1, ← hb.2]
          exact Bg.PathGeometry.dist_step_le _
        · rw [hp, hp', ← hb.1, ← hb.2, Bg.PathGeometry.dist_comm]
          exact Bg.PathGeometry.dist_step_le _
      have hd : siteDist Y p ≤ N := by
        rw [hp, Bg.PathGeometry.dist_vertex Y Y' (by omega)]
        omega
      have h1 := (norm_sub_le_edgeVariation V p p' hstep).trans (edgeVariation_le ha V Y p N hd)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (V p') (V p) (V Y)
      have h3 := ih (by omega)
      push_cast
      linarith
  have h := key N le_rfl
  have he : Bg.PathGeometry.pathVertex Y Y' N = Y' := by
    rw [← hlen]
    exact Bg.PathGeometry.vertex_end Y Y'
  rwa [he] at h

/-- The chord majorant is controlled by the local energy. -/
theorem exists_majorant_sq_le {r a : ℝ} (hr : 0 < r) (har : a ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (m : ℕ) (V : Config g.Y m) (x : g.X),
      g.majorant r V x ^ 2 ≤
        C * energy a (fun Y => (V Y : Amb m)) (g.index x) := by
  obtain ⟨S, hS, h⟩ := CompactForce.radial_moment r hr 0
  refine ⟨(2 * Real.exp r) ^ 2 * S, by positivity, fun g m V x => ?_⟩
  set W : g.Y → Amb m := fun Y => (V Y : Amb m) with hW
  set Y0 := g.index x with hY0
  set w : g.Y → ℝ := fun Y => Real.exp (-r * siteDist Y0 Y) with hw
  have hterm : ∀ e : Bond g.coarse, Real.exp (-r * bondDistance (g.index x) e) * chord V e ≤
      Real.exp r * (w e.1 * edgeVariation W e.1) := by
    intro e
    have hstep : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
    have h1 : chord V e ≤ edgeVariation W e.1 := by
      rw [chord, norm_sub_rev]
      exact norm_sub_le_edgeVariation W e.1 e.tip hstep
    have h2 : siteDist Y0 e.1 ≤ bondDistance (g.index x) e + 1 := by
      unfold bondDistance
      rw [← hY0]
      rcases le_total (siteDist Y0 e.1) (siteDist Y0 e.tip) with h3 | h3
      · rw [min_eq_left h3]
        exact Nat.le_succ _
      · rw [min_eq_right h3]
        refine (Bg.PathGeometry.dist_triangle Y0 e.tip e.1).trans ?_
        rw [Bg.PathGeometry.dist_comm e.tip]
        omega
    have h4 : (siteDist Y0 e.1 : ℝ) ≤ bondDistance (g.index x) e + 1 := by exact_mod_cast h2
    have h5 : Real.exp (-r * bondDistance (g.index x) e) ≤ Real.exp r * w e.1 := by
      rw [hw, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left h4 hr.le]
    rw [← mul_assoc]
    exact mul_le_mul h5 h1 (norm_nonneg _) (by positivity)
  have h1 : g.majorant r V x ≤ (2 * Real.exp r) * ∑ Y, w Y * edgeVariation W Y := by
    refine (Finset.sum_le_sum fun e _ => hterm e).trans_eq ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    push_cast
    ring
  have h0 : 0 ≤ g.majorant r V x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have h2 : (∑ Y, w Y * edgeVariation W Y) ^ 2 ≤
      (∑ Y, w Y) * ∑ Y, w Y * edgeVariation W Y ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Real.exp_nonneg _)
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (fun _ _ => le_of_eq (by ring))
  have h3 : ∑ Y, w Y ≤ S := by
    have : NeZero g.coarse := g.coarse_pos
    have := h g.coarse Y0
    simpa [hw] using this
  have h4 : ∑ Y, w Y * edgeVariation W Y ^ 2 ≤ energy a W Y0 := energy_anti har W Y0
  calc g.majorant r V x ^ 2 ≤ ((2 * Real.exp r) * ∑ Y, w Y * edgeVariation W Y) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = (2 * Real.exp r) ^ 2 * (∑ Y, w Y * edgeVariation W Y) ^ 2 := mul_pow _ _ 2
    _ ≤ (2 * Real.exp r) ^ 2 * (S * energy a W Y0) := by
        refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul h3 h4 ?_ hS.le)) (by positivity)
        exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    _ = _ := by ring

/-- Differences of the predicted spins at sites of nearby blocks. -/
theorem exists_predict_sub_le {B r a : ℝ} (hB : 0 < B) (hr : 0 < r) (ha : 0 ≤ a) (har : a ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (m : ℕ) (P : g.X → g.Y → ℝ) (V : Config g.Y m),
      (∀ x Y, |P x Y| ≤ B * Real.exp (-r * siteDist (g.index x) Y)) → (∀ x, ∑ Y, P x Y = 1) →
      ∀ x x' : g.X, siteDist (g.index x) (g.index x') ≤ 2 →
        ‖(∑ Y, P x Y • (V Y : Amb m)) - ∑ Y, P x' Y • (V Y : Amb m)‖ ≤
          C * Real.sqrt (energy a (fun Y => (V Y : Amb m)) (g.index x)) := by
  obtain ⟨S, hS, hsum⟩ := CompactForce.radial_moment (r / 2) (by positivity) 1
  refine ⟨S * (B * (1 + Real.exp (2 * r))), by positivity,
    fun g m P V hP h1 x x' hd => ?_⟩
  set W : g.Y → Amb m := fun Y => (V Y : Amb m) with hW
  set Y0 := g.index x with hY0
  set K := B * (1 + Real.exp (2 * r)) with hK
  have hK0 : 0 < K := by positivity
  have he : (∑ Y, P x Y • W Y) - ∑ Y, P x' Y • W Y = ∑ Y, (P x Y - P x' Y) • (W Y - W Y0) := by
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul,
      sub_self, sub_zero]
  have hc : ∀ Y, |P x Y - P x' Y| ≤ K * Real.exp (-r * siteDist Y0 Y) := by
    intro Y
    have h2 : siteDist Y0 Y ≤ siteDist (g.index x') Y + 2 := by
      have := Bg.PathGeometry.dist_triangle Y0 (g.index x') Y
      omega
    have h3 : (siteDist Y0 Y : ℝ) ≤ siteDist (g.index x') Y + 2 := by exact_mod_cast h2
    have h4 : Real.exp (-r * siteDist (g.index x') Y) ≤
        Real.exp (2 * r) * Real.exp (-r * siteDist Y0 Y) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left h3 hr.le]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (hP x Y) ((hP x' Y).trans
      (mul_le_mul_of_nonneg_left h4 hB.le))).trans_eq ?_
    rw [hK, ← hY0]
    ring
  have : NeZero g.coarse := g.coarse_pos
  have hterm : ∀ Y, ‖(P x Y - P x' Y) • (W Y - W Y0)‖ ≤ K * Real.sqrt (energy a W Y0) *
      ((1 + (siteDist Y0 Y : ℝ)) ^ 1 * Real.exp (-(r / 2) * siteDist Y0 Y)) := by
    intro Y
    set d : ℝ := (siteDist Y0 Y : ℝ) with hdd
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have h2 := norm_sub_le_energy ha W Y0 Y
    rw [← hdd, Real.sqrt_mul (Real.exp_nonneg _), ← Real.exp_half] at h2
    rw [norm_smul, Real.norm_eq_abs, pow_one]
    refine (mul_le_mul (hc Y) h2 (norm_nonneg _)
      (mul_nonneg hK0.le (Real.exp_nonneg _))).trans ?_
    have h3 : Real.exp (-r * d) * Real.exp (a * d / 2) ≤ Real.exp (-(r / 2) * d) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_right har hd0]
    have h4 : d * (Real.exp (-r * d) * Real.exp (a * d / 2)) ≤
        (1 + d) * Real.exp (-(r / 2) * d) :=
      mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hK0.le (Real.sqrt_nonneg (energy a W Y0)))
    refine le_of_eq_of_le ?_ h5
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Y _ => hterm Y).trans ?_)
  rw [← Finset.mul_sum, mul_assoc S, mul_comm S]
  exact mul_le_mul_of_nonneg_left (hsum g.coarse Y0) (mul_nonneg hK0.le (Real.sqrt_nonneg _))

end SigmaModel.TiltGrowthVariance
