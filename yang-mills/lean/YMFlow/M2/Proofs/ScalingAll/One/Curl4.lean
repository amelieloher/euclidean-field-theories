module

public import YMFlow.M2.Proofs.ScalingAll.One.Curl3
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Torus.Torus06

/-!
# Part (i) of l.scaling: the key bound `|Σ_y curl(J1_{(y,d)})(p) e^{ik·y}| ≤ C ℓ⁻²`
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow MeasureTheory Matrix

/-- The constant of the key bound. -/
@[expose] def keyC (C : ℝ) (r : ℕ) : ℝ := 1024 * symD C * symE C * 2 ^ (4 * r) * Lib.Haar.sumConst ^ 4

theorem keyC_nonneg {C : ℝ} (hC : 0 ≤ C) (r : ℕ) : 0 ≤ keyC C r := by
  unfold keyC
  have := symD_nonneg hC
  have := symE_nonneg hC
  have := Lib.Haar.sumConst_nonneg
  positivity

theorem prod_alias_le (z : Pt ℤ) {r : ℕ} (hr : 2 ≤ r) :
    ∏ α : Dir, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r ≤ ∏ α : Dir, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * 1) := by
  refine Finset.prod_le_prod (fun α _ => by positivity) fun α _ => ?_
  have h0 : (1 + |((z α : ℤ) : ℝ)|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg ((z α : ℤ) : ℝ)])
  exact pow_le_pow_of_le_one (by positivity) h0 (by omega)

/-- `|φ(u)| ≤ C ℓ⁻²` for `u ≠ 0` in `[-π,π]⁴`. -/
theorem phiC_le {p : BlockParams} (hb : Odd p.b) {Km Kmj : Kern} {j : ℕ} {c ν C : ℝ}
    {G G' : (Dir → ℝ) → Matrix Dir Dir ℂ} (hB0 : M2.KmAll.Body c ν C Km G)
    (hBj : M2.KmAll.Body c ν C Kmj G') (hC : 0 ≤ C) (hAl : Symbols.Alias p.b p.r j) (hr : 2 ≤ p.r)
    (pl : Plaq ℤ) (d : Dir) {u : Dir → ℝ} (hu : u ∈ kbox) (hu0 : u ≠ 0) :
    ‖phiC p Km Kmj j pl d u‖ ≤ keyC C p.r * ((p.b : ℝ)⁻¹) ^ (2 * j) := by
  have hℓ : Odd (p.b ^ j) := hb.pow
  set ℓ : ℝ := ((p.b ^ j : ℕ) : ℝ) with hℓdef
  have hℓ0 : 0 < ℓ := by rw [hℓdef]; exact_mod_cast hℓ.pos
  have hℓb : ℓ = (p.b : ℝ) ^ j := by rw [hℓdef]; push_cast; rfl
  have hD := symD_nonneg hC
  have hE := symE_nonneg hC
  have hterm : ∀ z ∈ centredCube (p.b ^ j), ‖gcurl p Km Kmj j pl d (Lib.Haar.fm ℓ z u)‖ ≤
      1024 * symD C * symE C * ℓ * (2 ^ (4 * p.r) * ℓ *
        ∏ α : Dir, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * 1)) := by
    intro z hz
    refine (gcurl_alias_le hb hB0 hBj hC pl d hu hu0 hz).trans ?_
    have hT := (hAl u hu).1 z (Lib.Haar.fineMom_mem_kbox hℓ hz hu)
    rw [Lib.Haar.fineMom_eq, ← hℓb] at hT
    gcongr
    exact hT.trans (mul_le_mul_of_nonneg_left (prod_alias_le z hr) (by positivity))
  unfold phiC
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsum := Lib.Haar.sum_alias_le hℓ 1 le_rfl
  calc (ℓ ^ 4)⁻¹ * ‖∑ z ∈ centredCube (p.b ^ j), gcurl p Km Kmj j pl d (Lib.Haar.fm ℓ z u)‖
      ≤ (ℓ ^ 4)⁻¹ * ∑ z ∈ centredCube (p.b ^ j), 1024 * symD C * symE C * ℓ * (2 ^ (4 * p.r) * ℓ *
        ∏ α : Dir, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * 1)) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (ℓ ^ 2)⁻¹ * (1024 * symD C * symE C * 2 ^ (4 * p.r)) *
        ∑ z ∈ centredCube (p.b ^ j), ∏ α : Dir, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        field_simp
    _ ≤ (ℓ ^ 2)⁻¹ * (1024 * symD C * symE C * 2 ^ (4 * p.r)) * Lib.Haar.sumConst ^ 4 := by gcongr
    _ = _ := by
        unfold keyC
        rw [hℓb, ← pow_mul, inv_pow, ← inv_pow, mul_comm j 2]
        ring

theorem abs_four_le (a b c d : ℝ) : |a + b - c - d| ≤ |a| + |b| + |c| + |d| :=
  abs_le.2 ⟨by linarith [neg_abs_le a, neg_abs_le b, le_abs_self c, le_abs_self d],
    by linarith [le_abs_self a, le_abs_self b, neg_abs_le c, neg_abs_le d]⟩

/-- **The key bound**: `|Σ_y curl(J1_{(y,d)})(p) e^{ik·y}| ≤ C ℓ⁻²` for every real `k`. -/
theorem curl_key {p : BlockParams} (hb : Odd p.b) {cL CL : ℝ} (hcL : 0 < cL) {Km Kmj J : Kern}
    {j : ℕ} {c ν C : ℝ} {G G' : (Dir → ℝ) → Matrix Dir Dir ℂ} (hB0 : M2.KmAll.Body c ν C Km G)
    (hBj : M2.KmAll.Body c ν C Kmj G') (hC : 0 ≤ C) (hB : M2.LiftAll.BodyOf p cL CL Km Kmj J j)
    (hAl : Symbols.Alias p.b p.r j) (hr : 2 ≤ p.r) (pl : Plaq ℤ) (d : Dir) (k : Dir → ℝ) :
    ‖Lib.Torus.tser (fun y => ((curl (col J (y, d)) pl : ℝ) : ℂ)) k‖ ≤ keyC C p.r * ((p.b : ℝ)⁻¹) ^ (2 * j) := by
  have hb1 : 1 ≤ p.b := hb.pos
  have hg := integrableOn_gcurl hb1 hcL hB0 hB pl d
  have hrow := body_rowB hb1 hcL hB
  have hs : ∀ e : Link ℤ, Summable fun y : Pt ℤ => |J e (y, d)| := fun e =>
    (hrow e).1.comp_injective (fun y y' h => (Prod.mk.inj h).1)
  refine tser_bound ?_ (integrableOn_phiC hb hg) (fun x => ?_) continuous_const (fun _ _ => rfl) ?_ k
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_)
      ((((hs (pl.1, pl.2.1.1)).add (hs (pl.1 + unit pl.2.1.1, pl.2.1.2))).add
        (hs (pl.1 + unit pl.2.1.2, pl.2.1.1))).add (hs (pl.1, pl.2.1.2)))
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp only [curl, col]
    exact abs_four_le _ _ _ _
  · have h := (curl_col_eq hb1 hcL hB0 hB pl (-x, d)).1
    dsimp only at h
    rw [alias_curl hb hg (-x), neg_neg] at h
    exact h
  · filter_upwards [ae_kbox, ae_restrict_of_ae (Measure.ae_ne volume (0 : Dir → ℝ))] with u hu hu0
    exact phiC_le hb hB0 hBj hC hAl hr pl d hu hu0

end YMFlow.M2.Proofs.ScalingAll
