module

public import YMFlow.M3.Proofs.Kernels.PolyU
public import YMFlow.M3.Proofs.Kernels.LatMat
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# l.kernels, helper: convolutions of the classes at infinity with summable kernels

For `U ∈ S^{s,1}` at infinity, `s ≤ 2`, and a kernel `c` with all moments, `Σ_y c(y)U(d - u_y)` is the Taylor sum of order
two up to an error which tends to `0` as `‖d‖ → ∞` (third derivatives tend to `0`; dominated convergence).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

section Rem

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma IsCl.fderiv' {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} (hf : IsCl s m f) : IsCl (s - 1) m (_root_.fderiv ℝ f) :=
  hf.fderiv.congr fun _ hx => fderivWithin_of_isOpen isOpen_Uo hx

lemma mem_Uo_of_ball {d x : Dir → ℝ} {r : ℝ} (hd : 1 / 2 ≤ ‖d‖) (hr : r ≤ ‖d‖ / 2) (hx : x ∈ closedBall d r) :
    1 / 4 ≤ ‖x‖ ∧ ‖d‖ / 2 ≤ ‖x‖ := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have h := norm_sub_norm_le d x
  rw [norm_sub_rev] at h
  constructor <;> linarith

lemma rem0 {V : (Dir → ℝ) → F} (hV : DifferentiableOn ℝ V Uo) {d u : Dir → ℝ} {r B : ℝ} (hd : 1 / 2 ≤ ‖d‖)
    (hr : r ≤ ‖d‖ / 2) (hB : ∀ x ∈ closedBall d r, ‖fderiv ℝ V x‖ ≤ B) (hu : ‖u‖ ≤ r) :
    ‖V (d - u) - V d‖ ≤ B * ‖u‖ := by
  have hb : ∀ x ∈ closedBall d r, HasFDerivWithinAt V (fderiv ℝ V x) (closedBall d r) x := fun x hx =>
    ((hV.differentiableAt (isOpen_Uo.mem_nhds (mem_Uo (mem_Uo_of_ball hd hr hx).1))).hasFDerivAt).hasFDerivWithinAt
  have h := (convex_closedBall d r).norm_image_sub_le_of_norm_hasFDerivWithin_le (x := d) (y := d - u) hb hB
    (mem_closedBall_self ((norm_nonneg u).trans hu)) (by rw [mem_closedBall, dist_eq_norm]; simpa using hu)
  simpa using h

lemma rem1 {V : (Dir → ℝ) → F} (hV : DifferentiableOn ℝ V Uo) {d u : Dir → ℝ} {r B : ℝ} (hd : 1 / 2 ≤ ‖d‖)
    (hr : r ≤ ‖d‖ / 2) (hB : ∀ x ∈ closedBall d r, ‖fderiv ℝ V x - fderiv ℝ V d‖ ≤ B) (hu : ‖u‖ ≤ r) :
    ‖V (d - u) - V d + fderiv ℝ V d u‖ ≤ B * ‖u‖ := by
  have hb : ∀ x ∈ closedBall d r, HasFDerivWithinAt V (fderiv ℝ V x) (closedBall d r) x := fun x hx =>
    ((hV.differentiableAt (isOpen_Uo.mem_nhds (mem_Uo (mem_Uo_of_ball hd hr hx).1))).hasFDerivAt).hasFDerivWithinAt
  have h := (convex_closedBall d r).norm_image_sub_le_of_norm_hasFDerivWithin_le' (x := d) (y := d - u) hb hB
    (mem_closedBall_self ((norm_nonneg u).trans hu)) (by rw [mem_closedBall, dist_eq_norm]; simpa using hu)
  simpa [sub_neg_eq_add] using h

lemma rem2 {V : (Dir → ℝ) → F} (hV : ContDiffOn ℝ ∞ V Uo) {d u : Dir → ℝ} {B : ℝ} (hd : 1 / 2 ≤ ‖d‖)
    (hu : ‖u‖ ≤ ‖d‖ / 2) (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ closedBall d ‖u‖, ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ V) d‖ ≤ B) :
    ‖V (d - u) - V d + fderiv ℝ V d u - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) d u u‖ ≤ B * ‖u‖ ^ 2 := by
  set T := fderiv ℝ (fderiv ℝ V) d
  have hV1 : ContDiffOn ℝ ∞ (fderiv ℝ V) Uo := hV.fderiv_of_isOpen isOpen_Uo (m := ∞) (by norm_num)
  have hdU : d ∈ Uo := mem_Uo (by linarith)
  have hsym : ∀ v w, T v w = T w v := by
    have h1 : ContDiffAt ℝ ∞ V d := hV.contDiffAt (isOpen_Uo.mem_nhds hdU)
    exact (ContDiffAt.isSymmSndFDerivAt h1 (by rw [minSmoothness_of_isRCLikeNormedField]; exact le_infty 2))
  have hg : ∀ x ∈ closedBall (0 : Dir → ℝ) ‖u‖, HasFDerivWithinAt
      (fun x => V (d - x) - V d + fderiv ℝ V d x - (1 / 2 : ℝ) • T x x)
      (-(fderiv ℝ V (d - x)) + fderiv ℝ V d - T x) (closedBall 0 ‖u‖) x := fun x hx => by
    have hx' : d - x ∈ closedBall d ‖u‖ := by
      rw [mem_closedBall, dist_eq_norm] at *; simpa using hx
    have h1 : HasFDerivAt V (fderiv ℝ V (d - x)) (d - x) := ((hV.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Uo.mem_nhds (mem_Uo (mem_Uo_of_ball hd hu hx').1))).hasFDerivAt
    have h2 := h1.comp x ((hasFDerivAt_id x).const_sub d)
    have h3 := (T.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
    have h4 := ((h2.sub_const (V d)).add ((fderiv ℝ V d).hasFDerivAt (x := x))).sub (h3.const_smul (1 / 2 : ℝ))
    refine (h4.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, _root_.sub_apply,
      _root_.add_apply, _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.flip_apply, id]
    rw [hsym v x, ← two_smul ℝ (T x v), smul_smul]
    norm_num
  have hb : ∀ x ∈ closedBall (0 : Dir → ℝ) ‖u‖,
      ‖-(fderiv ℝ V (d - x)) + fderiv ℝ V d - T x‖ ≤ B * ‖u‖ := fun x hx => by
    rw [mem_closedBall, dist_zero_right] at hx
    have h := rem1 (hV1.differentiableOn (by norm_num)) hd hu hB hx
    rw [← norm_neg] at h
    refine (le_of_eq ?_).trans (h.trans (by gcongr))
    congr 1
    abel
  have h := (convex_closedBall (0 : Dir → ℝ) ‖u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (x := 0) (y := u) hg hb
    (mem_closedBall_self (norm_nonneg u)) (by simp)
  simp only [sub_zero, sub_self, map_zero, zero_add, smul_zero] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- Growth of the classes. -/
lemma IsCl.growth {s : ℝ} (hs : s ≤ 2) {V : (Dir → ℝ) → F} (hV : IsCl s 1 V) :
    ∃ C, 0 ≤ C ∧ ∀ x, 1 / 4 ≤ ‖x‖ → ‖V x‖ ≤ C * (1 + ‖x‖) ^ 3 := by
  obtain ⟨C, hC, h⟩ := (hV.mono hs le_rfl).2 0 |>.nonneg
  refine ⟨C * 2, by positivity, fun x hx => ?_⟩
  have h1 := h x hx
  rw [norm_iteratedFDerivWithin_zero] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  unfold wt Lg
  have h2 : Real.log (2 + ‖x‖) ≤ 2 + ‖x‖ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [Nat.cast_zero, sub_zero, Real.rpow_two, pow_one]
  have h3 : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by gcongr; linarith
  calc ‖x‖ ^ 2 * Real.log (2 + ‖x‖) ≤ (1 + ‖x‖) ^ 2 * (2 * (1 + ‖x‖)) := by
        have := norm_nonneg x
        exact mul_le_mul h3 (by linarith) (Real.log_nonneg (by linarith)) (by positivity)
    _ = 2 * (1 + ‖x‖) ^ 3 := by ring

end Rem

/-- The remainder of order two. -/
def Rm (U : (Dir → ℝ) → ℂ) (d u : Dir → ℝ) : ℂ :=
  U (d - u) - U d + fderiv ℝ U d u - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ U) d u u

variable {U : (Dir → ℝ) → ℂ} {s : ℝ}

/-- The oscillation of a class with `s < 1` on balls of a fixed radius tends to `0`. -/
lemma IsCl.osc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : (Dir → ℝ) → F} (hs : s < 1)
    (hW : IsCl s 1 W) (r : ℝ) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ d : Dir → ℝ, R ≤ ‖d‖ → ∀ x ∈ closedBall d r, ‖W x - W d‖ ≤ ε := by
  have h3t : Tendsto (fun x => _root_.fderiv ℝ W x) (comap (fun x : Dir → ℝ => ‖x‖) atTop) (𝓝 0) :=
    hW.fderiv'.tendsto (by linarith) tendsto_comap
  have hη : 0 < ε / (1 + r) := by positivity
  have h4 := (Metric.tendsto_nhds.mp h3t) _ hη
  rw [eventually_comap] at h4
  obtain ⟨R, hR⟩ := eventually_atTop.mp h4
  refine ⟨max 1 (max (2 * r) (2 * R)), fun d hd x hx => ?_⟩
  have n1 := (le_max_left _ _).trans hd
  have n2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have n3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have h := rem0 (hW.1.differentiableOn (by norm_num)) (d := d) (u := d - x) (r := r) (B := ε / (1 + r)) (by linarith)
    (by linarith) (fun x hx => by
      have := (mem_Uo_of_ball (by linarith) (by linarith) hx).2
      have h5 := hR ‖x‖ (by linarith) x rfl
      rw [dist_zero_right] at h5
      exact h5.le) (by rw [mem_closedBall, dist_comm, dist_eq_norm] at hx; exact hx)
  rw [sub_sub_cancel] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hx
  nlinarith

/-- A class with `s ≤ 0` grows at most like `‖u‖` on balls: the Lipschitz bound. -/
lemma IsCl.lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : (Dir → ℝ) → F} (hs : s ≤ 0)
    (hW : IsCl s 1 W) : ∃ C, 0 ≤ C ∧ ∀ (d : Dir → ℝ) (r : ℝ), 1 / 2 ≤ ‖d‖ → r ≤ ‖d‖ / 2 → ∀ x ∈ closedBall d r,
      ‖W x - W d‖ ≤ C * r := by
  obtain ⟨C, hC, h⟩ := (hW.fderiv'.mono (show s - 1 ≤ -1 by linarith) le_rfl).2 0 |>.nonneg
  refine ⟨C * 12, by positivity, fun d r hd hr x hx => ?_⟩
  have hx' : ‖d - x‖ ≤ r := by rw [mem_closedBall, dist_comm, dist_eq_norm] at hx; exact hx
  have h1 := rem0 (hW.1.differentiableOn (by norm_num)) (d := d) (u := d - x) (r := r) (B := C * 12) hd hr
    (fun x hx => by
      have hx4 := (mem_Uo_of_ball hd hr hx).1
      have := h x hx4
      rw [norm_iteratedFDerivWithin_zero] at this
      refine this.trans ?_
      gcongr
      have hxp : 0 < ‖x‖ := by linarith
      unfold wt Lg
      rw [Nat.cast_zero, sub_zero, Real.rpow_neg_one, pow_one]
      have : Real.log (2 + ‖x‖) ≤ 2 + ‖x‖ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [inv_mul_le_iff₀ hxp]
      linarith) hx'
  rw [sub_sub_cancel] at h1
  exact h1.trans (by gcongr)

/-- The remainder tends to `0` for fixed `u`. -/
lemma tendsto_Rm (hs : s ≤ 2) (hU : IsCl s 1 U) {d : ℕ → Dir → ℝ} (hd : Tendsto (fun n => ‖d n‖) atTop atTop)
    (u : Dir → ℝ) : Tendsto (fun n => Rm U (d n) u) atTop (𝓝 0) := by
  have h2 : IsCl (s - 1 - 1) 1 (fderiv ℝ (fderiv ℝ U)) := hU.fderiv'.fderiv'
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (2 * (1 + ‖u‖ ^ 2)) := by positivity
  obtain ⟨R, hR⟩ := h2.osc (by linarith) ‖u‖ (norm_nonneg u) hη
  filter_upwards [hd.eventually_ge_atTop (max 1 (max (2 * ‖u‖) R))] with n hn
  have n1 := (le_max_left _ _).trans hn
  have n2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have h := rem2 hU.1 (d := d n) (u := u) (by linarith) (by linarith) hη.le (hR (d n) n3)
  rw [dist_zero_right]
  refine lt_of_le_of_lt h ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [pow_nonneg (norm_nonneg u) 2]

/-- The remainder has a polynomial bound. -/
lemma Rm_bound (hs : s ≤ 2) (hU : IsCl s 1 U) : ∃ C, 0 ≤ C ∧ ∀ d u : Dir → ℝ, 1 / 2 ≤ ‖d‖ →
    (d - u = 0 ∨ 1 / 4 ≤ ‖d - u‖) → ‖Rm U d u‖ ≤ C * (1 + ‖u‖) ^ 5 := by
  obtain ⟨C0, h0, b0⟩ := hU.growth hs
  obtain ⟨C1, h1, b1⟩ := hU.fderiv'.growth (by linarith)
  obtain ⟨C2, h2, b2⟩ := hU.fderiv'.fderiv'.growth (by linarith)
  obtain ⟨C3, h3, b3⟩ := hU.fderiv'.fderiv'.lip (by linarith)
  set K := C0 + ‖U 0‖ + C0 + C1 + C2
  refine ⟨C3 + 27 * K, by positivity, fun d u hd hdu => ?_⟩
  have hu1 : (1 : ℝ) ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  rcases le_or_gt ‖u‖ (‖d‖ / 2) with h | h
  · have := rem2 hU.1 hd h (B := C3 * ‖u‖) (by positivity) (b3 d ‖u‖ hd h)
    refine (show ‖Rm U d u‖ ≤ _ from this).trans ?_
    calc C3 * ‖u‖ * ‖u‖ ^ 2 = C3 * ‖u‖ ^ 3 := by ring
      _ ≤ C3 * (1 + ‖u‖) ^ 3 := by gcongr; linarith
      _ ≤ C3 * (1 + ‖u‖) ^ 5 := by gcongr; norm_num
      _ ≤ _ := by gcongr; linarith [show 0 ≤ 27 * K by positivity]
  · have hd3 : (1 + ‖d‖) ^ 3 ≤ 27 * (1 + ‖u‖) ^ 3 := by
      calc (1 + ‖d‖) ^ 3 ≤ (3 * (1 + ‖u‖)) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    have hd4 : (1 + ‖d - u‖) ^ 3 ≤ 27 * (1 + ‖u‖) ^ 3 := by
      have := norm_sub_le d u
      calc (1 + ‖d - u‖) ^ 3 ≤ (3 * (1 + ‖u‖)) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    set w := (1 + ‖u‖) ^ 3
    have hw : 1 ≤ w := one_le_pow₀ hu1
    have hd' : 1 / 4 ≤ ‖d‖ := by linarith
    have e0 : ‖U (d - u)‖ ≤ (C0 + ‖U 0‖) * (27 * w) := by
      rcases hdu with h' | h'
      · rw [h']
        calc ‖U 0‖ ≤ (C0 + ‖U 0‖) * 1 := by linarith
          _ ≤ _ := by gcongr; linarith
      · refine (b0 _ h').trans ?_
        gcongr
        linarith [norm_nonneg (U 0)]
    have e1 : ‖U d‖ ≤ C0 * (27 * w) := (b0 d hd').trans (by gcongr)
    have e2 : ‖fderiv ℝ U d u‖ ≤ C1 * (27 * w) * ‖u‖ :=
      ((fderiv ℝ U d).le_opNorm u).trans (by gcongr; exact (b1 d hd').trans (by gcongr))
    have e3 : ‖fderiv ℝ (fderiv ℝ U) d u u‖ ≤ C2 * (27 * w) * ‖u‖ * ‖u‖ :=
      ((fderiv ℝ (fderiv ℝ U) d).le_opNorm₂ u u).trans (by gcongr; exact (b2 d hd').trans (by gcongr))
    have e4 : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ U) d u u‖ ≤ C2 * (27 * w) * ‖u‖ * ‖u‖ := by
      rw [norm_smul]
      have : ‖(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
      nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ U) d u u)]
    have e5 : ‖Rm U d u‖ ≤ ‖U (d - u)‖ + ‖U d‖ + ‖fderiv ℝ U d u‖ + ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ U) d u u‖ := by
      unfold Rm
      exact (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
    have hu2 : ‖u‖ ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
    have hu3 : ‖u‖ * ‖u‖ ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
    have hu4 : (1 : ℝ) ≤ (1 + ‖u‖) ^ 2 := one_le_pow₀ hu1
    set v := (1 + ‖u‖) ^ 2
    have e6 : (1 + ‖u‖) ^ 5 = w * v := by ring
    rw [e6]
    calc ‖Rm U d u‖ ≤ (C0 + ‖U 0‖) * (27 * w) * v + C0 * (27 * w) * v + C1 * (27 * w) * v + C2 * (27 * w) * v := by
          refine e5.trans ?_
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact e0.trans (le_mul_of_one_le_right (by positivity) hu4)
          · exact e1.trans (le_mul_of_one_le_right (by positivity) hu4)
          · exact e2.trans (by gcongr)
          · rw [mul_assoc] at e4
            exact e4.trans (by gcongr)
      _ = 27 * K * (w * v) := by ring
      _ ≤ _ := by gcongr; linarith

/-! ## The sums -/

lemma clm_eq_pd (d u : Dir → ℝ) : fderiv ℝ U d u = ∑ a, (u a : ℂ) * pd a U d := by
  have h : u = ∑ a, u a • (Pi.single a 1 : Dir → ℝ) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Complex.real_smul]; rfl

lemma pd2_eq (hU : ContDiffOn ℝ ∞ U Uo) {d : Dir → ℝ} (hd : d ∈ Uo) (a b : Dir) :
    pd a (pd b U) d = fderiv ℝ (fderiv ℝ U) d (Pi.single a 1) (Pi.single b 1) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ U) d :=
    ((hU.fderiv_of_isOpen isOpen_Uo (m := ∞) (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (isOpen_Uo.mem_nhds hd)
  have h2 := (h1.hasFDerivAt).clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ) : Dir → ℝ) d)
  show fderiv ℝ (fun x => fderiv ℝ U x (Pi.single b 1)) d (Pi.single a 1) = _
  rw [h2.fderiv]
  simp

lemma clm2_eq_pd (hU : ContDiffOn ℝ ∞ U Uo) {d : Dir → ℝ} (hd : d ∈ Uo) (u : Dir → ℝ) :
    fderiv ℝ (fderiv ℝ U) d u u = ∑ a, ∑ b, (u a : ℂ) * (u b : ℂ) * pd a (pd b U) d := by
  have h : u = ∑ a, u a • (Pi.single a 1 : Dir → ℝ) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ∀ T : (Dir → ℝ) →L[ℝ] (Dir → ℝ) →L[ℝ] ℂ, T u u =
      ∑ a, ∑ b, (u a : ℂ) * (u b : ℂ) * T (Pi.single a 1) (Pi.single b 1) := fun T => by
    conv_lhs => rw [h]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, Complex.real_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pd2_eq hU hd]

/-- The Taylor sum of order two. -/
def TS (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (U : (Dir → ℝ) → ℂ) (d : Dir → ℝ) : ℂ :=
  (∑' y, c y) * U d - ∑ a, (∑' y, c y * (u y a : ℂ)) * pd a U d +
    (1 / 2) * ∑ a, ∑ b, (∑' y, c y * (u y a : ℂ) * (u y b : ℂ)) * pd a (pd b U) d

lemma Mom.summ {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u) : Summable c :=
  Summable.of_norm (by simpa using hc 0)

lemma Mom.summ1 {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u) (a : Dir) : Summable fun y => c y * (u y a : ℂ) :=
  (hc.mul_coord a).summ

lemma Mom.summ2 {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u) (a b : Dir) :
    Summable fun y => c y * (u y a : ℂ) * (u y b : ℂ) :=
  ((hc.mul_coord a).mul_coord b).summ

/-- The Taylor polynomial summed against the kernel. -/
lemma hasSum_TS (hU : ContDiffOn ℝ ∞ U Uo) {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u) {d : Dir → ℝ}
    (hd : d ∈ Uo) : HasSum (fun y => c y * (U d - fderiv ℝ U d (u y) +
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ U) d (u y) (u y))) (TS c u U d) := by
  have h0 := hc.summ.hasSum.mul_right (U d)
  have h1 := hasSum_sum (s := Finset.univ) fun a _ => (hc.summ1 a).hasSum.mul_right (pd a U d)
  have h2 := (hasSum_sum (s := Finset.univ) fun a _ => hasSum_sum (s := Finset.univ) fun b _ =>
    (hc.summ2 a b).hasSum.mul_right (pd a (pd b U) d)).mul_left (1 / 2)
  refine ((h0.sub h1).add h2).congr_fun ?_
  intro y
  rw [clm_eq_pd, clm2_eq_pd hU hd, Complex.real_smul]
  simp only [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring

/-- **Convolutions at infinity**: the Taylor sum of order two. -/
theorem tendsto_conv_TS (hs : s ≤ 2) (hU : IsCl s 1 U) {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u)
    {d : ℕ → Dir → ℝ} (hd : Tendsto (fun n => ‖d n‖) atTop atTop)
    (hdu : ∀ n y, d n - u y = 0 ∨ 1 / 4 ≤ ‖d n - u y‖) :
    Tendsto (fun n => ∑' y, c y * U (d n - u y) - TS c u U (d n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := Rm_bound hs hU
  have hS : Summable fun y => C * (‖c y‖ * (1 + ‖u y‖) ^ 5) := (hc 5).mul_left C
  have hbd : ∀ n, 1 / 2 ≤ ‖d n‖ → ∀ y, ‖c y * Rm U (d n) (u y)‖ ≤ C * (‖c y‖ * (1 + ‖u y‖) ^ 5) := fun n hn y => by
    rw [norm_mul]
    calc ‖c y‖ * ‖Rm U (d n) (u y)‖ ≤ ‖c y‖ * (C * (1 + ‖u y‖) ^ 5) := by gcongr; exact hb _ _ hn (hdu n y)
      _ = _ := by ring
  have hlim : Tendsto (fun n => ∑' y, c y * Rm U (d n) (u y)) atTop (𝓝 (∑' y : Pt ℤ, c y * 0)) := by
    refine tendsto_tsum_of_dominated_convergence hS (fun y => (tendsto_Rm hs hU hd (u y)).const_mul (c y)) ?_
    filter_upwards [hd.eventually_ge_atTop (1 / 2)] with n hn y using hbd n hn y
  simp only [mul_zero, tsum_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hd.eventually_ge_atTop (1 / 2)] with n hn
  have hT := hasSum_TS hU.1 hc (d := d n) (mem_Uo (by linarith))
  have hR : Summable fun y => c y * Rm U (d n) (u y) := Summable.of_norm_bounded hS (hbd n hn)
  have hsum := hR.hasSum.add hT
  have e : (fun y => c y * Rm U (d n) (u y) + c y * (U (d n) - fderiv ℝ U (d n) (u y) +
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ U) (d n) (u y) (u y))) = fun y => c y * U (d n - u y) := by
    funext y; unfold Rm; ring
  rw [e] at hsum
  rw [hsum.tsum_eq, add_sub_cancel_right]

end YMFlow.M3.Proofs.Kernels
