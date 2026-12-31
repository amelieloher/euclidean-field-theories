module

public import SigmaModel.Statements.Loc.Filling
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Compatible fillings of the subdivision

`LocFillFeasible.Stmt`, L2836-L2852. Normalize where the Euclidean extension has
norm at least one half. Prescribe one path per shared edge, extend to each cell,
and use the shared values when a coordinate step crosses a cell edge.
-/

public section

namespace SigmaModel.LocFeasible

open scoped RealInnerProductSpace
open Set

private theorem spin_norm {n : ℕ} (a : Sph n) : ‖(a : Amb n)‖ = 1 := by
  simp

private noncomputable def unitSpin {n : ℕ} (v : Amb n) (hv : v ≠ 0) : Sph n :=
  ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private theorem unitSpin_of_norm_one {n : ℕ} (a : Sph n) :
    unitSpin (a : Amb n) (by rw [← norm_ne_zero_iff, spin_norm]; norm_num) = a := by
  apply Subtype.ext
  change ‖(a : Amb n)‖⁻¹ • (a : Amb n) = a
  rw [spin_norm, inv_one, one_smul]

theorem spin_dist_le_two {n : ℕ} (a b : Sph n) : dist a b ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  convert norm_sub_le (a : Amb n) (b : Amb n) using 1
  norm_num [spin_norm]

private theorem unitSpin_dist {n : ℕ} {x y : Amb n}
    (hx : (1 : ℝ) / 2 ≤ ‖x‖) (hy : (1 : ℝ) / 2 ≤ ‖y‖) :
    dist (unitSpin x (norm_pos_iff.mp (by linarith)))
      (unitSpin y (norm_pos_iff.mp (by linarith))) ≤ 4 * ‖x - y‖ := by
  have hx₀ : 0 < ‖x‖ := by linarith
  have hy₀ : 0 < ‖y‖ := by linarith
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ _
  have heq : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  rw [heq]
  have hInv : ‖x‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hx₀).2 (by linarith)
  have hscalar : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = ‖x‖⁻¹ * |‖y‖ - ‖x‖| := by
    rw [← abs_of_nonneg hy₀.le, ← abs_mul, abs_of_nonneg hy₀.le, sub_mul, inv_mul_cancel₀ hy₀.ne']
    conv_lhs => rw [← inv_mul_cancel₀ hx₀.ne', ← mul_sub]
    rw [abs_mul,
      abs_of_pos (inv_pos.mpr hx₀)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hx₀.le), norm_smul, Real.norm_eq_abs, hscalar]
  have hback : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    simpa [norm_sub_rev y x] using abs_norm_sub_norm_le y x
  calc
    _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_left hback (inv_nonneg.mpr hx₀.le)) _
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hInv) (norm_nonneg (x - y))]

private theorem exists_perpendicular {n : ℕ} (hn : 3 ≤ n) (a b : Sph n) :
    ∃ c : Sph n, ⟪(a : Amb n), (c : Amb n)⟫ = 0 ∧ ⟪(b : Amb n), (c : Amb n)⟫ = 0 := by
  classical
  let s : Finset (Amb n) := {(a : Amb n), (b : Amb n)}
  let K := Submodule.span ℝ (s : Set (Amb n))
  have hK : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card s).trans (by
      calc
        s.card ≤ ({(b : Amb n)} : Finset (Amb n)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp)
  have hdim := K.finrank_add_finrank_orthogonal
  have hAmb : Module.finrank ℝ (Amb n) = n := by
    simp [Amb, EuclideanSpace]
  rw [hAmb] at hdim
  have hne : Kᗮ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨c, hc, hc₀⟩ := Kᗮ.ne_bot_iff.mp hne
  refine ⟨unitSpin c hc₀, ?_, ?_⟩
  · change ⟪(a : Amb n), ‖c‖⁻¹ • c⟫ = 0
    rw [real_inner_smul_right, (K.mem_orthogonal c).mp hc _ (Submodule.subset_span (by simp [s]))]
    simp
  · change ⟪(b : Amb n), ‖c‖⁻¹ • c⟫ = 0
    rw [real_inner_smul_right, (K.mem_orthogonal c).mp hc _ (Submodule.subset_span (by simp [s]))]
    simp

private theorem lerp_norm {n : ℕ} {a b : Sph n} (hab : ⟪(a : Amb n), (b : Amb n)⟫ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (1 : ℝ) / 2 ≤ ‖(1 - t) • (a : Amb n) + t • (b : Amb n)‖ := by
  have hs := norm_add_sq_real ((1 - t) • (a : Amb n)) (t • (b : Amb n))
  rw [real_inner_smul_left, real_inner_smul_right, hab, norm_smul_of_nonneg (by linarith [ht.2]),
    norm_smul_of_nonneg ht.1, spin_norm, spin_norm] at hs
  by_contra! h
  nlinarith [norm_nonneg ((1 - t) • (a : Amb n) + t • (b : Amb n)),
    sq_nonneg (t - 1 / 2), mul_nonneg (show 0 ≤ 1 / 2 + ‖(1 - t) • (a : Amb n) +
      t • (b : Amb n)‖ by positivity) (sub_nonneg.mpr h.le)]

private theorem orthogonalPath {n : ℕ} {a b : Sph n}
    (hab : ⟪(a : Amb n), (b : Amb n)⟫ = 0) :
    ∃ f : ℝ → Sph n, f 0 = a ∧ f 1 = b ∧ LipschitzOnWith 8 f (Icc 0 1) := by
  let h (t : ℝ) := (1 - t) • (a : Amb n) + t • (b : Amb n)
  have hnorm (t) (ht : t ∈ Icc 0 1) : (1 : ℝ) / 2 ≤ ‖h t‖ := lerp_norm hab ht
  let f (t : ℝ) := if ht : t ∈ Icc 0 1 then
    unitSpin (h t) (norm_pos_iff.mp (by linarith [hnorm t ht])) else a
  have h0 : h 0 = a := by simp [h]
  have h1 : h 1 = b := by simp [h]
  refine ⟨f, ?_, ?_, LipschitzOnWith.of_dist_le_mul ?_⟩
  · simpa only [f, dite_eq_left (show (0 : ℝ) ∈ Icc 0 1 by norm_num), h0]
      using unitSpin_of_norm_one a
  · simpa only [f, dite_eq_left (show (1 : ℝ) ∈ Icc 0 1 by norm_num), h1]
      using unitSpin_of_norm_one b
  intro x hx y hy
  simp only [f, dite_eq_left hx, dite_eq_left hy]
  refine (unitSpin_dist (hnorm x hx) (hnorm y hy)).trans ?_
  have heq : h x - h y = (x - y) • ((b : Amb n) - a) := by
    simp only [h, smul_sub, sub_smul, one_smul]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, Real.dist_eq]
  have hd : ‖(b : Amb n) - a‖ ≤ 2 := spin_dist_le_two b a
  norm_num
  nlinarith [mul_nonneg (abs_nonneg (x - y)) (sub_nonneg.mpr hd)]

open Classical in
private theorem exists_edge_path {n : ℕ} (hn : 3 ≤ n) (a b : Sph n) :
    ∃ f : ℝ → Sph n, f 0 = a ∧ f 1 = b ∧ LipschitzOnWith 16 f (Icc 0 1) := by
  obtain ⟨c, hac, hbc⟩ := exists_perpendicular hn a b
  obtain ⟨f, hf₀, hf₁, hf⟩ := orthogonalPath hac
  obtain ⟨g, hg₀, hg₁, hg⟩ := orthogonalPath ((real_inner_comm _ _).trans hbc)
  let p (t : ℝ) := if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)
  have hp₀ : p 0 = a := by norm_num [p, hf₀]
  have hp₁ : p 1 = b := by norm_num [p, hg₁]
  refine ⟨p, hp₀, hp₁, LipschitzOnWith.of_dist_le_mul ?_⟩
  suffices horder : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      dist (p x) (p y) ≤ 16 * (y - x) by
    intro x hx y hy
    rcases le_total x y with h | h
    · simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)] using horder x hx y hy h
    · simpa [dist_comm (p y) (p x), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
        using horder y hy x hx h
  intro x hx y hy hxy
  by_cases hyl : y ≤ 1 / 2
  · have hx' : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
    have hy' : 2 * y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith⟩
    have hh := hf.dist_le_mul _ hx' _ hy'
    rw [Real.dist_eq, abs_of_nonpos (by linarith : 2 * x - 2 * y ≤ 0)] at hh
    simp only [p, ite_eq_left (hxy.trans hyl), ite_eq_left hyl]
    norm_num at hh
    linarith
  by_cases hxl : x ≤ 1 / 2
  · have hx' : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
    have hy' : 2 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
    have hleft := hf.dist_le_mul _ hx' 1 (by norm_num)
    have hright := hg.dist_le_mul 0 (by norm_num) _ hy'
    rw [hf₁, Real.dist_eq, abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0)] at hleft
    rw [hg₀, Real.dist_eq, abs_of_nonpos (by linarith : 0 - (2 * y - 1) ≤ 0)] at hright
    simp only [p, ite_eq_left hxl, ite_eq_right hyl]
    refine (dist_triangle _ c _).trans ?_
    norm_num at hleft hright
    linarith
  · have hx' : 2 * x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
    have hy' : 2 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
    have hh := hg.dist_le_mul _ hx' _ hy'
    rw [Real.dist_eq, abs_of_nonpos (by linarith : 2 * x - 1 - (2 * y - 1) ≤ 0)] at hh
    simp only [p, ite_eq_right hxl, ite_eq_right hyl]
    norm_num at hh
    linarith


abbrev InUnitInterval (x : ℝ) := x ∈ Icc 0 1
private abbrev Endpoint (x : ℝ) := x = 0 ∨ x = 1

private theorem endpoint_inside {x : ℝ} (h : Endpoint x) : InUnitInterval x := by
  rcases h with rfl | rfl <;> norm_num

private theorem eq_or_far {x y : ℝ} (hx : Endpoint x) (hy : Endpoint y) :
    x = y ∨ |x - y| = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private theorem norm_eq_max (z : Fin 2 → ℝ) :
    ‖z‖ = max |z 0| |z 1| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have h := (pi_norm_le_iff_of_nonempty z).mp (le_refl ‖z‖)
    exact max_le (h 0) (h 1)

private theorem sphere_to_box {z : Fin 2 → ℝ} (hz : ‖z‖ = 1) :
    InUnitInterval ((z 0 + 1) / 2) ∧ InUnitInterval ((z 1 + 1) / 2) ∧
      (Endpoint ((z 0 + 1) / 2) ∨ Endpoint ((z 1 + 1) / 2)) := by
  have h0 := (le_max_left |z 0| |z 1|).trans_eq ((norm_eq_max z).symm.trans hz)
  have h1 := (le_max_right |z 0| |z 1|).trans_eq ((norm_eq_max z).symm.trans hz)
  have a := abs_le.mp h0
  have b := abs_le.mp h1
  refine ⟨⟨by linarith [a.1], by linarith [a.2]⟩,
    ⟨by linarith [b.1], by linarith [b.2]⟩, ?_⟩
  rw [norm_eq_max, max_def] at hz
  split at hz
  · right
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hz with h | h
    · right; linarith
    · left; linarith
  · left
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hz with h | h
    · right; linarith
    · left; linarith

private def boxToSquare (x y : ℝ) : Fin 2 → ℝ := ![2 * x - 1, 2 * y - 1]

private theorem boxToSquare_norm {x y : ℝ} (hx : InUnitInterval x) (hy : InUnitInterval y) :
    ‖boxToSquare x y‖ ≤ 1 := by
  rw [norm_eq_max, max_le_iff]
  change |2 * x - 1| ≤ 1 ∧ |2 * y - 1| ≤ 1
  exact ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

private theorem boxToSquare_boundary {x y : ℝ} (hx : InUnitInterval x) (hy : InUnitInterval y)
    (h : Endpoint x ∨ Endpoint y) : ‖boxToSquare x y‖ = 1 := by
  refine le_antisymm (boxToSquare_norm hx hy) ?_
  rw [norm_eq_max]
  change 1 ≤ max |2 * x - 1| |2 * y - 1|
  rcases h with (rfl | rfl) | (rfl | rfl)
  · apply (show 1 ≤ |2 * (0 : ℝ) - 1| by norm_num).trans (le_max_left _ _)
  · apply (show 1 ≤ |2 * (1 : ℝ) - 1| by norm_num).trans (le_max_left _ _)
  · apply (show 1 ≤ |2 * (0 : ℝ) - 1| by norm_num).trans (le_max_right _ _)
  · apply (show 1 ≤ |2 * (1 : ℝ) - 1| by norm_num).trans (le_max_right _ _)

private theorem boxToSquare_dist (x y a b : ℝ) :
    dist (boxToSquare x y) (boxToSquare a b) = 2 * max |x - a| |y - b| := by
  rw [dist_eq_norm, norm_eq_max]
  change max |2 * x - 1 - (2 * a - 1)| |2 * y - 1 - (2 * b - 1)| = _
  rw [show 2 * x - 1 - (2 * a - 1) = 2 * (x - a) by ring,
    show 2 * y - 1 - (2 * b - 1) = 2 * (y - b) by ring, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_max_of_nonneg _ _ (by norm_num)).symm

private theorem box_fill {n : ℕ} {C : NNReal}
    (fill : ∀ f : {z : Fin 2 → ℝ // ‖z‖ = 1} → Sph n, LipschitzWith 32 f →
      ∃ g : (Fin 2 → ℝ) → Sph n,
        LipschitzOnWith C g (Metric.closedBall 0 1) ∧ ∀ z : {z : Fin 2 → ℝ // ‖z‖ = 1}, g z = f z)
    (f : ℝ → ℝ → Sph n)
    (hf : ∀ x y a b, InUnitInterval x → InUnitInterval y → InUnitInterval a → InUnitInterval b →
      (Endpoint x ∨ Endpoint y) → (Endpoint a ∨ Endpoint b) →
      dist (f x y) (f a b) ≤ 32 * max |x - a| |y - b|) :
    ∃ g : ℝ → ℝ → Sph n,
      (∀ x y, InUnitInterval x → InUnitInterval y → (Endpoint x ∨ Endpoint y) → g x y = f x y) ∧
      ∀ x y a b, InUnitInterval x → InUnitInterval y → InUnitInterval a → InUnitInterval b →
        dist (g x y) (g a b) ≤ (2 * (C : ℝ)) * max |x - a| |y - b| := by
  let f' (z : {z : Fin 2 → ℝ // ‖z‖ = 1}) := f ((z.val 0 + 1) / 2) ((z.val 1 + 1) / 2)
  have hf' : LipschitzWith 32 f' := LipschitzWith.of_dist_le_mul fun z z' => by
    obtain ⟨hx, hy, hb⟩ := sphere_to_box z.property
    obtain ⟨hx', hy', hb'⟩ := sphere_to_box z'.property
    refine (hf _ _ _ _ hx hy hx' hy' hb hb').trans ?_
    rw [Subtype.dist_eq, dist_eq_norm, norm_eq_max]
    change 32 * max |(z.val 0 + 1) / 2 - (z'.val 0 + 1) / 2|
      |(z.val 1 + 1) / 2 - (z'.val 1 + 1) / 2| ≤ 32 * max |z.val 0 - z'.val 0| |z.val 1 - z'.val 1|
    gcongr 1
    apply max_le
    · rw [show (z.val 0 + 1) / 2 - (z'.val 0 + 1) / 2 = (z.val 0 - z'.val 0) / 2 by ring,
        abs_div, abs_two]
      exact (by linarith [abs_nonneg (z.val 0 - z'.val 0)] :
        |z.val 0 - z'.val 0| / 2 ≤ |z.val 0 - z'.val 0|).trans (le_max_left _ _)
    · rw [show (z.val 1 + 1) / 2 - (z'.val 1 + 1) / 2 = (z.val 1 - z'.val 1) / 2 by ring,
        abs_div, abs_two]
      exact (by linarith [abs_nonneg (z.val 1 - z'.val 1)] :
        |z.val 1 - z'.val 1| / 2 ≤ |z.val 1 - z'.val 1|).trans (le_max_right _ _)
  obtain ⟨g, hg, hfg⟩ := fill f' hf'
  refine ⟨fun x y => g (boxToSquare x y), ?_, ?_⟩
  · intro x y hx hy h
    have he := hfg ⟨boxToSquare x y, boxToSquare_boundary hx hy h⟩
    change g (boxToSquare x y) = f ((2 * x - 1 + 1) / 2) ((2 * y - 1 + 1) / 2) at he
    convert he using 2 <;> ring
  · intro x y a b hx hy ha hb
    have hxy : boxToSquare x y ∈ Metric.closedBall 0 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using boxToSquare_norm hx hy
    have hab : boxToSquare a b ∈ Metric.closedBall 0 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using boxToSquare_norm ha hb
    have he := hg.dist_le_mul _ hxy _ hab
    rw [boxToSquare_dist] at he
    nlinarith only [he]

section Trace

variable {n : ℕ} (H V : ℝ → ℝ → Sph n)

private noncomputable def trace (x y : ℝ) : Sph n := if Endpoint y then H y x else V x y

private theorem trace_horizontal (x y : ℝ) (hy : Endpoint y) :
    trace H V x y = H y x := by simp [trace, hy]

private theorem trace_vertical
    (corner : ∀ x y, Endpoint x → Endpoint y → H y x = V x y) (x y : ℝ) (hx : Endpoint x) :
    trace H V x y = V x y := by
  by_cases hy : Endpoint y
  · exact (trace_horizontal H V x y hy).trans (corner x y hx hy)
  · simp [trace, hy]

private theorem parallel_trace_bound (F : ℝ → ℝ → Sph n)
    (hF : ∀ c, Endpoint c → LipschitzOnWith 16 (F c) (Icc 0 1))
    {c c' t t' : ℝ} (hc : Endpoint c) (hc' : Endpoint c')
    (ht : InUnitInterval t) (ht' : InUnitInterval t') :
    dist (F c t) (F c' t') ≤ 32 * max |t - t'| |c - c'| := by
  rcases eq_or_far hc hc' with rfl | h
  · have hbound := (hF c hc).dist_le_mul _ ht _ ht'
    change _ ≤ 16 * dist t t' at hbound
    rw [Real.dist_eq] at hbound
    exact hbound.trans (by linarith [le_max_left |t - t'| |c - c|, abs_nonneg (t - t')])
  · rw [h]
    exact (spin_dist_le_two _ _).trans (by linarith [le_max_right |t - t'| (1 : ℝ)])

private theorem crossing_trace_bound
    (corner : ∀ x y, Endpoint x → Endpoint y → H y x = V x y)
    (hH : ∀ c, Endpoint c → LipschitzOnWith 16 (H c) (Icc 0 1))
    (hV : ∀ c, Endpoint c → LipschitzOnWith 16 (V c) (Icc 0 1))
    {x y a b : ℝ} (hy : Endpoint y) (ha : Endpoint a)
    (hx : InUnitInterval x) (hb : InUnitInterval b) :
    dist (H y x) (V a b) ≤ 32 * max |x - a| |y - b| := by
  have hleft := (hH y hy).dist_le_mul x hx a (endpoint_inside ha)
  have hright := (hV a ha).dist_le_mul y (endpoint_inside hy) b hb
  change _ ≤ 16 * dist x a at hleft
  change _ ≤ 16 * dist y b at hright
  rw [Real.dist_eq] at hleft hright
  refine (dist_triangle _ (H y a) _).trans ?_
  rw [corner a y ha hy] at hleft ⊢
  linarith [le_max_left |x - a| |y - b|, le_max_right |x - a| |y - b|]

private theorem trace_bound
    (corner : ∀ x y, Endpoint x → Endpoint y → H y x = V x y)
    (hH : ∀ c, Endpoint c → LipschitzOnWith 16 (H c) (Icc 0 1))
    (hV : ∀ c, Endpoint c → LipschitzOnWith 16 (V c) (Icc 0 1))
    (x y a b : ℝ) (hx : InUnitInterval x) (hy : InUnitInterval y)
    (ha : InUnitInterval a) (hb : InUnitInterval b)
    (hxy : Endpoint x ∨ Endpoint y) (hab : Endpoint a ∨ Endpoint b) :
    dist (trace H V x y) (trace H V a b) ≤ 32 * max |x - a| |y - b| := by
  rcases hxy with hx' | hy' <;> rcases hab with ha' | hb'
  · rw [trace_vertical H V corner x y hx', trace_vertical H V corner a b ha', max_comm]
    exact parallel_trace_bound V hV hx' ha' hy hb
  · rw [trace_vertical H V corner x y hx', trace_horizontal H V a b hb', dist_comm,
      abs_sub_comm x a, abs_sub_comm y b]
    exact crossing_trace_bound H V corner hH hV hb' hx' ha hy
  · rw [trace_horizontal H V x y hy', trace_vertical H V corner a b ha']
    exact crossing_trace_bound H V corner hH hV hy' ha' hx hb
  · rw [trace_horizontal H V x y hy', trace_horizontal H V a b hb']
    exact parallel_trace_bound H hH hy' hb' hx ha

end Trace

open Classical in
private noncomputable def spinAt {n : ℕ} (p : Sph n) (z : Amb n) : Sph n :=
  if h : (1 : ℝ) / 2 ≤ ‖z‖ then unitSpin z (norm_pos_iff.mp (by linarith)) else p

private theorem spinAt_dist {n : ℕ} (p : Sph n) {x y : Amb n}
    (hx : (1 : ℝ) / 2 ≤ ‖x‖) (hy : (1 : ℝ) / 2 ≤ ‖y‖) :
    dist (spinAt p x) (spinAt p y) ≤ 4 * ‖x - y‖ := by
  simpa only [spinAt, dite_eq_left hx, dite_eq_left hy] using unitSpin_dist hx hy

private theorem spinAt_eq {n : ℕ} (p a : Sph n) : spinAt p (a : Amb n) = a := by
  simpa only [spinAt, dite_eq_left (show (1 : ℝ) / 2 ≤ ‖(a : Amb n)‖ by
    rw [spin_norm]; norm_num)] using unitSpin_of_norm_one a

private theorem edge_fill {n : ℕ} (hn : 3 ≤ n) (p : Sph n) (F : ℝ → Amb n)
    (hF : ∀ x y, InUnitInterval x → InUnitInterval y → ‖F x - F y‖ ≤ 1 / 4 * |x - y|) :
    ∃ e : ℝ → Sph n, e 0 = spinAt p (F 0) ∧ e 1 = spinAt p (F 1) ∧
      LipschitzOnWith 16 e (Icc 0 1) ∧
      ((∀ t, InUnitInterval t → (1 : ℝ) / 2 ≤ ‖F t‖) → ∀ t, e t = spinAt p (F t)) := by
  by_cases h : ∀ t, InUnitInterval t → (1 : ℝ) / 2 ≤ ‖F t‖
  · refine ⟨fun t => spinAt p (F t), rfl, rfl, LipschitzOnWith.of_dist_le_mul ?_, fun _ _ => rfl⟩
    intro x hx y hy
    have hh := (spinAt_dist p (h x hx) (h y hy)).trans
      (mul_le_mul_of_nonneg_left (hF x y hx hy) (by norm_num : (0 : ℝ) ≤ 4))
    change _ ≤ 16 * dist x y
    rw [Real.dist_eq]
    linarith [abs_nonneg (x - y)]
  · obtain ⟨e, e0, e1, he⟩ := exists_edge_path hn (spinAt p (F 0)) (spinAt p (F 1))
    exact ⟨e, e0, e1, he, fun ha => (h ha).elim⟩

/-- A coordinate square with sides described by additive maps. -/
@[expose] def cellPoint {X : Type} [AddCommGroup X] (D E : ℝ →+ X) (p : X) (x y : ℝ) : X :=
  p + D x + E y

/-- Uniform cell estimates, with identical values on each shared edge. -/
structure FilledGrid {X : Type} [AddCommGroup X] {n : ℕ}
    (D E : ℝ →+ X) (F : X → Amb n) (K : ℝ) where
  value : X → ℝ → ℝ → Sph n
  bound : ∀ p x y a b, InUnitInterval x → InUnitInterval y → InUnitInterval a → InUnitInterval b →
    dist (value p x y) (value p a b) ≤ K * max |x - a| |y - b|
  horiz : ∀ p y, InUnitInterval y → value p 1 y = value (p + D 1) 0 y
  vert : ∀ p x, InUnitInterval x → value p x 1 = value (p + E 1) x 0
  unit : ∀ p x y (a : Sph n), InUnitInterval x → InUnitInterval y →
    F (cellPoint D E p x y) = a → value p x y = a

theorem exists_filled_grid {n : ℕ} (hn : 3 ≤ n) (squareFill : LocSquareFill.Stmt) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : Type} [AddCommGroup X] (D E : ℝ →+ X) (F : X → Amb n)
      (_p₀ : Sph n),
      (∀ p x y a b, InUnitInterval x → InUnitInterval y → InUnitInterval a → InUnitInterval b →
        ‖F (cellPoint D E p x y) - F (cellPoint D E p a b)‖ ≤
          1 / 4 * max |x - a| |y - b|) →
      Nonempty (FilledGrid D E F K) := by
  classical
  obtain ⟨C, hC⟩ := squareFill n hn 32
  let K : ℝ := max 1 (2 * (C : ℝ))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro X _ D E F p₀ hF
  have hEdge (J : ℝ →+ X) (hJ : J = D ∨ J = E) (p : X) :
      ∃ e : ℝ → Sph n, e 0 = spinAt p₀ (F p) ∧ e 1 = spinAt p₀ (F (p + J 1)) ∧
        LipschitzOnWith 16 e (Icc 0 1) ∧
        ((∀ t, InUnitInterval t → (1 : ℝ) / 2 ≤ ‖F (p + J t)‖) →
          ∀ t, e t = spinAt p₀ (F (p + J t))) := by
    have h0 : InUnitInterval (0 : ℝ) := by norm_num
    have hh (x y : ℝ) (hx : InUnitInterval x) (hy : InUnitInterval y) :
        ‖F (p + J x) - F (p + J y)‖ ≤ 1 / 4 * |x - y| := by
      rcases hJ with rfl | rfl
      · simpa [cellPoint, max_eq_left (abs_nonneg (x - y))] using hF p x 0 y 0 hx h0 hy h0
      · simpa [cellPoint, max_eq_right (abs_nonneg (x - y))] using hF p 0 x 0 y h0 hx h0 hy
    simpa using edge_fill hn p₀ (fun t => F (p + J t)) hh
  choose H hH₀ hH₁ hH hHgood using hEdge D (Or.inl rfl)
  choose V hV₀ hV₁ hV hVgood using hEdge E (Or.inr rfl)
  have oneCell (p : X) :
      ∃ g : ℝ → ℝ → Sph n,
        (∀ x y a b, InUnitInterval x → InUnitInterval y → InUnitInterval a → InUnitInterval b →
          dist (g x y) (g a b) ≤ K * max |x - a| |y - b|) ∧
        (∀ x y, InUnitInterval x → Endpoint y → g x y = H (p + E y) x) ∧
        (∀ x y, Endpoint x → InUnitInterval y → g x y = V (p + D x) y) ∧
        ∀ x y (a : Sph n), InUnitInterval x → InUnitInterval y →
          F (cellPoint D E p x y) = a → g x y = a := by
    let h (y x : ℝ) := H (p + E y) x
    let v (x y : ℝ) := V (p + D x) y
    have hc (x y : ℝ) (hx : Endpoint x) (hy : Endpoint y) : h y x = v x y := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [h, v, hH₀, hH₁, hV₀, hV₁, add_right_comm]
    by_cases good : ∀ x y, InUnitInterval x → InUnitInterval y →
        (1 : ℝ) / 2 ≤ ‖F (cellPoint D E p x y)‖
    · refine ⟨fun x y => spinAt p₀ (F (cellPoint D E p x y)), ?_, ?_, ?_, ?_⟩
      · intro x y a b hx hy ha hb
        have hh := (spinAt_dist p₀ (good x y hx hy) (good a b ha hb)).trans
          (mul_le_mul_of_nonneg_left (hF p x y a b hx hy ha hb) (by norm_num : (0 : ℝ) ≤ 4))
        calc
          _ ≤ 1 * max |x - a| |y - b| := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((abs_nonneg _).trans (le_max_left _ _))
      · intro x y _ hy
        rw [hHgood (p + E y) (fun t ht => by
          simpa [cellPoint, add_right_comm] using good t y ht (endpoint_inside hy))]
        simp [cellPoint, add_right_comm]
      · intro x y hx _
        rw [hVgood (p + D x) (fun t ht => good x t (endpoint_inside hx) ht)]
        rfl
      · intro x y a _ _ he
        change spinAt p₀ (F (cellPoint D E p x y)) = a
        rw [he, spinAt_eq]
    · obtain ⟨g, htrace, hg⟩ := box_fill hC (trace h v)
        (trace_bound h v hc (fun y _ => hH (p + E y)) (fun x _ => hV (p + D x)))
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro x y a b hx hy ha hb
        exact (hg x y a b hx hy ha hb).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) ((abs_nonneg _).trans (le_max_left _ _)))
      · intro x y hx hy
        exact (htrace x y hx (endpoint_inside hy) (Or.inr hy)).trans (trace_horizontal h v x y hy)
      · intro x y hx hy
        exact (htrace x y (endpoint_inside hx) hy (Or.inl hx)).trans (trace_vertical h v hc x y hx)
      · intro x y a hx hy he
        exfalso
        apply good
        intro z t hz ht
        have hh := hF p x y z t hx hy hz ht
        rw [he] at hh
        have hd : max |x - z| |y - t| ≤ 1 :=
          max_le (abs_le.mpr ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩)
            (abs_le.mpr ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.1]⟩)
        have hnorm := norm_le_norm_sub_add (a : Amb n) (F (cellPoint D E p z t))
        rw [spin_norm] at hnorm
        linarith
  choose g hg gh gv gu using oneCell
  refine ⟨⟨g, hg, ?_, ?_, gu⟩⟩
  · intro p y hy
    rw [gv p 1 y (Or.inr rfl) hy, gv _ 0 y (Or.inl rfl) hy, map_zero, add_zero]
  · intro p x hx
    rw [gh p x 1 hx (Or.inr rfl), gh _ x 0 hx (Or.inl rfl), map_zero, add_zero]


private noncomputable def stitchLine {n : ℕ} (f : ℤ → ℝ → Sph n) (x : ℝ) : Sph n :=
  f ⌊x⌋ (x - (⌊x⌋ : ℤ))

private theorem offset_mem (x : ℝ) : x - (⌊x⌋ : ℤ) ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩

private theorem stitchLine_at {n : ℕ} {f : ℤ → ℝ → Sph n}
    (h : ∀ j, f j 1 = f (j + 1) 0) (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 1) :
    stitchLine f ((i : ℝ) + t) = f i t := by
  by_cases h1 : t = 1
  · subst t
    have hc : (i : ℝ) + 1 = ((i + 1 : ℤ) : ℝ) := by push_cast; rfl
    rw [hc, stitchLine, Int.floor_intCast, sub_self, h]
  · have ht' : t < 1 := lt_of_le_of_ne ht.2 h1
    have hi : ⌊(i : ℝ) + t⌋ = i := Int.floor_eq_iff.mpr
      ⟨by linarith [ht.1], by linarith⟩
    rw [stitchLine, hi, add_sub_cancel_left]

private theorem stitchLine_bound {n : ℕ} {f : ℤ → ℝ → Sph n} {K : ℝ}
    (h : ∀ j, f j 1 = f (j + 1) 0)
    (hf : ∀ j a b, a ∈ Icc 0 1 → b ∈ Icc 0 1 → dist (f j a) (f j b) ≤ K * |a - b|)
    {x d : ℝ} (hd : d ∈ Icc 0 1) :
    dist (stitchLine f x) (stitchLine f (x + d)) ≤ K * d := by
  let i := ⌊x⌋
  let t := x - (i : ℝ)
  have ht : t ∈ Icc 0 1 := offset_mem x
  have hx : x = (i : ℝ) + t := by dsimp [t]; ring
  have he := stitchLine_at h i t ht
  rw [← hx] at he
  by_cases htd : t + d ≤ 1
  · have htd' : t + d ∈ Icc 0 1 := ⟨by linarith [ht.1, hd.1], htd⟩
    have he' := stitchLine_at h i (t + d) htd'
    rw [← add_assoc, ← hx] at he'
    rw [he, he']
    have hb := hf i t (t + d) ht htd'
    rwa [show t - (t + d) = -d by ring, abs_neg, abs_of_nonneg hd.1] at hb
  · have htd' : t + d - 1 ∈ Icc 0 1 := ⟨by linarith, by linarith [ht.2, hd.2]⟩
    have he' := stitchLine_at h (i + 1) (t + d - 1) htd'
    have hd' : ((i + 1 : ℤ) : ℝ) + (t + d - 1) = x + d := by
      push_cast
      linarith
    rw [hd'] at he'
    rw [he, he']
    have hleft := hf i t 1 ht (by norm_num)
    have hright := hf (i + 1) 0 (t + d - 1) (by norm_num) htd'
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hleft
    rw [abs_of_nonpos (sub_nonpos.mpr htd'.1), ← h] at hright
    exact (dist_triangle _ (f i 1) _).trans (by linarith)

namespace FilledGrid

variable {X : Type} [AddCommGroup X] {n : ℕ} {D E : ℝ →+ X} {F : X → Amb n} {K : ℝ}
  (g : FilledGrid D E F K)

noncomputable def stitched (x y : ℝ) : Sph n :=
  g.value (D (⌊x⌋ : ℤ) + E (⌊y⌋ : ℤ)) (x - (⌊x⌋ : ℤ)) (y - (⌊y⌋ : ℤ))

theorem stitched_unit (x y : ℝ) (a : Sph n) (h : F (D x + E y) = a) :
    g.stitched x y = a := by
  apply g.unit _ _ _ a (offset_mem x) (offset_mem y)
  have hx : D (⌊x⌋ : ℤ) + D (x - (⌊x⌋ : ℤ)) = D x := by
    rw [← map_add]
    congr 1
    ring
  have hy : E (⌊y⌋ : ℤ) + E (y - (⌊y⌋ : ℤ)) = E y := by
    rw [← map_add]
    congr 1
    ring
  rw [cellPoint, add_right_comm (D _) (E _) (D _), add_assoc, hx, hy]
  exact h

theorem stitched_horizontal {x y d : ℝ} (hd : d ∈ Icc 0 1) :
    dist (g.stitched x y) (g.stitched (x + d) y) ≤ K * d := by
  let s := y - (⌊y⌋ : ℤ)
  let f (j : ℤ) (t : ℝ) := g.value (D j + E (⌊y⌋ : ℤ)) t s
  have hj (j : ℤ) : f j 1 = f (j + 1) 0 := by
    have h := g.horiz (D j + E (⌊y⌋ : ℤ)) s (offset_mem y)
    simpa [f, Int.cast_add, map_add, add_right_comm] using h
  refine stitchLine_bound hj (fun i a b ha hb => ?_) hd
  simpa [f, max_eq_left (abs_nonneg (a - b))] using
    g.bound (D i + E (⌊y⌋ : ℤ)) a s b s ha (offset_mem y) hb (offset_mem y)

theorem stitched_vertical {x y d : ℝ} (hd : d ∈ Icc 0 1) :
    dist (g.stitched x y) (g.stitched x (y + d)) ≤ K * d := by
  let s := x - (⌊x⌋ : ℤ)
  let f (j : ℤ) (t : ℝ) := g.value (D (⌊x⌋ : ℤ) + E j) s t
  have hj (j : ℤ) : f j 1 = f (j + 1) 0 := by
    have h := g.vert (D (⌊x⌋ : ℤ) + E j) s (offset_mem x)
    simpa [f, Int.cast_add, map_add, add_assoc] using h
  refine stitchLine_bound hj (fun i a b ha hb => ?_) hd
  simpa [f, max_eq_right (abs_nonneg (a - b))] using
    g.bound (D (⌊x⌋ : ℤ) + E i) s a s b (offset_mem x) ha (offset_mem x) hb

theorem stitched_horizontal_period (m : ℤ) (hm : D m = 0) (x y : ℝ) :
    g.stitched (x + m) y = g.stitched x y := by
  simp [stitched, Int.floor_add_intCast, map_add, hm, add_sub_add_right_eq_sub]

theorem stitched_vertical_period (m : ℤ) (hm : E m = 0) (x y : ℝ) :
    g.stitched x (y + m) = g.stitched x y := by
  simp [stitched, Int.floor_add_intCast, map_add, hm, add_sub_add_right_eq_sub]

end FilledGrid

end SigmaModel.LocFeasible
