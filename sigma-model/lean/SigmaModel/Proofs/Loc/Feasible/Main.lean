module

public import SigmaModel.Proofs.Loc.Feasible.Grid
public import SigmaModel.Proofs.Loc.Filling.Square
public import SigmaModel.Proofs.Loc.Feasible.Torus

/-!
# Strict feasibility of the boundary filling

`LocFillFeasible.Stmt`, statement L2819-L2825 and proof L2827-L2852.
-/

public section

namespace SigmaModel

open Set
open LocFeasible

private noncomputable def horizontal {v w : ℕ} (s : ℝ) : ℝ →+ ContinuousTorus v w where
  toFun x := torusPoint (x / s) 0
  map_zero' := by simp [torusPoint]
  map_add' x y := by simp [torusPoint, add_div]

private noncomputable def vertical {v w : ℕ} (s : ℝ) : ℝ →+ ContinuousTorus v w where
  toFun y := torusPoint 0 (y / s)
  map_zero' := by simp [torusPoint]
  map_add' x y := by simp [torusPoint, add_div]

private theorem cell_torusDist {v w : ℕ} (s t : ℝ) (p : ContinuousTorus v w) (x y a b : ℝ) :
    torusDist (cellPoint (horizontal s) (vertical t) p x y)
        (cellPoint (horizontal s) (vertical t) p a b) ≤
      |(x - a) / s| + |(y - b) / t| := by
  change dist (p.1 + ((x / s : ℝ) : AddCircle (v : ℝ)) + (↑(0 : ℝ)))
      (p.1 + ((a / s : ℝ) : AddCircle (v : ℝ)) + (↑(0 : ℝ))) +
    dist (p.2 + (↑(0 : ℝ)) + ((y / t : ℝ) : AddCircle (w : ℝ)))
      (p.2 + (↑(0 : ℝ)) + ((b / t : ℝ) : AddCircle (w : ℝ))) ≤ _
  simp only [AddCircle.coe_zero, add_zero, dist_eq_norm, add_sub_add_left_eq_sub]
  simpa only [torusDist, torusPoint, dist_eq_norm, ← sub_div] using
    torusDist_points (v := v) (w := w) (x / s) (y / t) (a / s) (b / t)

private theorem grid_coords {v w : ℕ} {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    horizontal (v := v) (w := w) s (x * s) + vertical t (y * t) = torusPoint x y := by
  apply Prod.ext <;> simp [horizontal, vertical, torusPoint, hs, ht]

private theorem scale_bounds {v : ℕ} (hv : 0 < v) {k : ℝ} (hk : 0 < k) (hm : 1 ≤ (v : ℝ) * k) :
    let m := ⌈(v : ℝ) * (8 * k)⌉
    let s := (m : ℝ) / v
    0 < s ∧ 8 * k ≤ s ∧ s ≤ 16 * k ∧ (v : ℝ) * s = (m : ℝ) := by
  dsimp
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hl := Int.le_ceil ((v : ℝ) * (8 * k))
  have hu := Int.ceil_lt_add_one ((v : ℝ) * (8 * k))
  have hlow : 8 * k ≤ (⌈(v : ℝ) * (8 * k)⌉ : ℝ) / v := by
    apply (le_div_iff₀ hv').2
    simpa [mul_comm] using hl
  refine ⟨by linarith, hlow, (div_le_iff₀ hv').2 (by nlinarith), ?_⟩
  rw [mul_comm, div_mul_cancel₀ _ hv'.ne']

private theorem scaled_coord_bound {s k d : ℝ} (hs : 0 < s) (hks : 8 * k ≤ s) :
    k * |d / s| ≤ |d| / 8 := by
  rw [abs_div, abs_of_pos hs, ← mul_div_assoc, div_le_iff₀ hs]
  calc
    _ = (|d| / 8) * (8 * k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hks (by positivity)

private theorem val_succ_wrap {α : Type} {v : ℕ} [NeZero v] (hv : 1 < v)
    {s : ℝ} {m : ℤ} (hm : (v : ℝ) * s = (m : ℝ)) (f : ℝ → α)
    (hper : f m = f 0) (x : ZMod v) :
    f (((x + 1).val : ℝ) * s) = f ((x.val : ℝ) * s + s) := by
  have hx : x.val < v := x.val_lt
  have hxval : (x + 1).val = (x.val + 1) % v := by
    let : Fact (1 < v) := ⟨hv⟩
    rw [ZMod.val_add, ZMod.val_one]
  by_cases h : x.val + 1 < v
  · rw [hxval, Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · have hwrap : x.val + 1 = v := by omega
    have he : (v : ℝ) = (x.val : ℝ) + 1 := by exact_mod_cast hwrap.symm
    rw [hxval, hwrap, Nat.mod_self, Nat.cast_zero, zero_mul, ← hper, ← hm, he, add_mul, one_mul]

private theorem square_tip {v w : ℕ} (x : Site v w) (i : Fin 2) :
    (Periods.square v w).tip (x, i) = x + SigmaModel.step v w i := by
  fin_cases i <;> simp [Periods.tip, Periods.step, Periods.square, unitStep, SigmaModel.step]

private theorem keep_boundary {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (A : Finset G) (u : ℝ) (q f : Config G n)
    (hf : ∀ x ∈ T.locBoundary A, f x = q x)
    (hb : ∀ e : EdgeOf G, ‖T.diff f e‖ < u / 2) :
    ∃ q', T.IsShortFilling A u q q' := by
  classical
  let q' x := if x ∈ A then f x else q x
  refine ⟨q', fun x hx => ite_eq_right hx, ?_⟩
  intro e he
  have eq_start : q' e.1 = f e.1 := by
    by_cases hs : e.1 ∈ A
    · simp [q', hs]
    · have hmem : e.1 ∈ T.locBoundary A :=
        ⟨hs, T.tip e, he.resolve_left hs, e.2, Or.inl rfl⟩
      simp [q', hs, hf _ hmem]
  have eq_tip : q' (T.tip e) = f (T.tip e) := by
    by_cases ht : T.tip e ∈ A
    · simp [q', ht]
    · have hmem : T.tip e ∈ T.locBoundary A :=
        ⟨ht, e.1, he.resolve_right ht, e.2, Or.inr rfl⟩
      simp [q', ht, hf _ hmem]
  simpa only [Periods.diff, eq_start, eq_tip] using hb e

private theorem scaled_torus_grid {v w n : ℕ} [NeZero v] [NeZero w]
    (hv : 3 ≤ v) (hw : 3 ≤ w) {k K : ℝ} (hk : 0 < k) (hK : 1 ≤ K)
    (hvk : 1 ≤ (v : ℝ) * k) (hwk : 1 ≤ (w : ℝ) * k) (hsmall : 16 * k ≤ 1)
    (F : ContinuousTorus v w → Amb n) (p₀ : Sph n)
    (hF : ∀ x y, ‖F x - F y‖ ≤ k * torusDist x y)
    (fill : ∀ {X : Type} [AddCommGroup X] (D E : ℝ →+ X) (F : X → Amb n)
      (_p₀ : Sph n),
      (∀ p x y a b, InUnitInterval x → InUnitInterval y → InUnitInterval a → InUnitInterval b →
        ‖F (cellPoint D E p x y) - F (cellPoint D E p a b)‖ ≤
          1 / 4 * max |x - a| |y - b|) →
      Nonempty (FilledGrid D E F K)) :
    ∃ f : Config (Site v w) n, (∀ x (a : Sph n), F (sitePoint x) = a → f x = a) ∧
      ∀ e : EdgeOf (Site v w), ‖(Periods.square v w).diff f e‖ ≤ K * (16 * k) := by
  let m := ⌈(v : ℝ) * (8 * k)⌉
  let l := ⌈(w : ℝ) * (8 * k)⌉
  let s := (m : ℝ) / v
  let t := (l : ℝ) / w
  obtain ⟨hs, hks, hsb, hms⟩ := scale_bounds (by omega : 0 < v) hk hvk
  obtain ⟨ht, hkt, htb, hmt⟩ := scale_bounds (by omega : 0 < w) hk hwk
  change 0 < s at hs
  change 0 < t at ht
  obtain ⟨g⟩ := fill (horizontal s) (vertical t) F p₀ (by
    intro p x y a b _ _ _ _
    refine (hF _ _).trans
      ((mul_le_mul_of_nonneg_left (cell_torusDist s t p x y a b) hk.le).trans ?_)
    rw [mul_add]
    have hx := scaled_coord_bound (d := x - a) hs hks
    have hy := scaled_coord_bound (d := y - b) ht hkt
    linarith [le_max_left |x - a| |y - b|, le_max_right |x - a| |y - b|])
  let f (x : Site v w) := g.stitched ((x.1.val : ℝ) * s) ((x.2.val : ℝ) * t)
  refine ⟨f, ?_, ?_⟩
  · intro x a h
    apply g.stitched_unit
    rw [grid_coords hs.ne' ht.ne']
    exact h
  have hm : horizontal (v := v) (w := w) s m = 0 := by
    have hd : (m : ℝ) / s = v := by apply (div_eq_iff hs.ne').2; exact hms.symm
    simp [horizontal, torusPoint, hd, AddCircle.coe_period]
  have hl : vertical (v := v) (w := w) t l = 0 := by
    have hd : (l : ℝ) / t = w := by apply (div_eq_iff ht.ne').2; exact hmt.symm
    simp [vertical, torusPoint, hd, AddCircle.coe_period]
  rintro ⟨x, i⟩
  change dist (f ((Periods.square v w).tip (x, i))) (f x) ≤ _
  rw [dist_comm, square_tip]
  fin_cases i
  · change dist (g.stitched ((x.1.val : ℝ) * s) ((x.2.val : ℝ) * t))
      (g.stitched (((x.1 + 1).val : ℝ) * s) ((x.2 + 0).val * t)) ≤ _
    rw [add_zero, val_succ_wrap (by omega : 1 < v) hms (fun z => g.stitched z _) (by
      simpa using g.stitched_horizontal_period m hm 0 ((x.2.val : ℝ) * t))]
    exact (g.stitched_horizontal ⟨hs.le, hsb.trans hsmall⟩).trans
      (mul_le_mul_of_nonneg_left hsb (by linarith))
  · change dist (g.stitched ((x.1.val : ℝ) * s) ((x.2.val : ℝ) * t))
      (g.stitched (((x.1 + 0).val : ℝ) * s) ((x.2 + 1).val * t)) ≤ _
    rw [add_zero, val_succ_wrap (by omega : 1 < w) hmt (g.stitched _) (by
      simpa using g.stitched_vertical_period l hl ((x.1.val : ℝ) * s) 0)]
    exact (g.stitched_vertical ⟨ht.le, htb.trans hsmall⟩).trans
      (mul_le_mul_of_nonneg_left htb (by linarith))

theorem LocFillFeasible.proof : LocFillFeasible.Stmt := by
  intro n hn
  obtain ⟨K, hK, fill⟩ := exists_filled_grid hn LocSquareFill.proof
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let ε₀ := (128 * (n : ℝ) * K)⁻¹
  have hc : 0 < 128 * (n : ℝ) * K := by positivity
  refine ⟨ε₀, inv_pos.mpr hc, ?_⟩
  intro v w _ _ hv hw ε u hε hε₀ hu hsize A
  dsimp only
  intro q hq
  let T := Periods.square v w
  by_cases huge : 4 < u
  · refine ⟨q, fun _ _ => rfl, ?_⟩
    intro e _
    exact (spin_dist_le_two (q (T.tip e)) (q e.1)).trans_lt (by linarith)
  have hcap : 128 * (n : ℝ) * K * ε ≤ 1 := by
    calc
      _ ≤ 128 * (n : ℝ) * K * ε₀ := mul_le_mul_of_nonneg_left hε₀ hc.le
      _ = 1 := mul_inv_cancel₀ hc.ne'
  let k := (n : ℝ) * (ε * u)
  have hk : 0 < k := by dsimp [k]; positivity
  have hsv : 1 ≤ (v : ℝ) * (ε * u) := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (v : ℝ) (w : ℝ))
      (mul_nonneg hε.le hu.le)
    exact (by simpa [mul_assoc] using hsize : 1 ≤ min (v : ℝ) (w : ℝ) * (ε * u)).trans h
  have hsw : 1 ≤ (w : ℝ) * (ε * u) := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (v : ℝ) (w : ℝ))
      (mul_nonneg hε.le hu.le)
    exact (by simpa [mul_assoc] using hsize : 1 ≤ min (v : ℝ) (w : ℝ) * (ε * u)).trans h
  have hnk : ε * u ≤ k := by simpa [k] using
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hε.le hu.le)
  have hvk : 1 ≤ (v : ℝ) * k := hsv.trans (mul_le_mul_of_nonneg_left hnk (Nat.cast_nonneg v))
  have hwk : 1 ≤ (w : ℝ) * k := hsw.trans (mul_le_mul_of_nonneg_left hnk (Nat.cast_nonneg w))
  have hb : K * (16 * k) ≤ u / 8 := by
    have h := mul_le_mul_of_nonneg_right hcap (show 0 ≤ u / 8 by positivity)
    dsimp [k]
    nlinarith only [h]
  have hsmall : 16 * k ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hK (show 0 ≤ 16 * k by positivity)
    linarith
  obtain ⟨F, hF, hLip⟩ := exists_torus_extension (by omega : 1 ≤ n)
    (mul_nonneg hε.le hu.le) (T.locBoundary A) q hq
  obtain ⟨f, hunit, hbound⟩ := scaled_torus_grid hv hw hk hK hvk hwk hsmall F (q 0)
    hLip fill
  exact keep_boundary T A u q f (fun x hx => hunit x (q x) (hF x hx)) fun e =>
    (hbound e).trans_lt (hb.trans_lt (by linarith))

end SigmaModel
