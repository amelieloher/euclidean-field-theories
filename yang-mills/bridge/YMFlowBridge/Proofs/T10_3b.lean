import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Statements.Group
import YM.Next.FOUNDATIONS.TestBounds
import YM.Next.RANK.Scatter
import YM.Planned.ATOM_REGULAR_ESTIMATE.Norm

/-!
# Proof of T10.3b

The coefficient scale follows from the predecessor band and the drift bound of the prefix family.
-/

namespace Bridge.T10_3b

open YM YM.RG YM.RG.Supply

theorem coefficient_scale {n : ℕ} {p : Sheet (G n)} {b : YM.Lattice.Side}
    (scale : T10_1.Stmt) {F : HS.PrefixFamily p b} {nn v i : ℕ}
    {u : Rep (G n) ((F.levels nn).S.side i v)}
    {w : Rep (G n) ((F.levels nn).S.side (i + 1) v)} (hu : Coarse F nn v i u w)
    (h12 : 12 ≤ (F.levels nn).clock.hatBeta i)
    (hd : 3 * ((G n).slopeConstant * Real.log b.val) ≤ (F.levels nn).clock.hatBeta i) :
    (F.levels nn).clock.hatBeta i / 4 ≤ u.beta ∧
      u.beta ≤ 3 * (F.levels nn).clock.hatBeta i := by
  let d := (G n).slopeConstant * Real.log b.val
  have hb : 0 < Real.log b.val := by
    rw [← F.block nn i hu.lt]
    exact HS.step_pos (F.levels nn) i
  have dpos : 0 < d := mul_pos (Gauge.slopeConstant_pos (HS.SU.simple n)) hb
  have hnext := HS.h_step (F.levels nn) i
  rw [F.block nn i hu.lt] at hnext
  have hw := hu.band
  change (F.levels nn).clock.hatBeta (i + 1) / 2 ≤ w.beta ∧
    w.beta ≤ 2 * (F.levels nn).clock.hatBeta (i + 1) at hw
  rw [show (F.levels nn).clock.hatBeta (i + 1) = (F.levels nn).clock.hatBeta i + d from hnext] at hw
  have hrelay := hu.relays.drift
  rw [F.block nn i hu.lt] at hrelay
  exact scale.1 _ d _ _ dpos h12 hd hw.1 hw.2 (hrelay.trans (F.drift nn i hu.lt))

open YMFlow YM.Lattice YM.Wilson
open scoped ContDiff

theorem cover_distance {s : Side} (B : ℕ) (S : Support s) (o : Lattice.Site s) (ho : o ∈ S)
    (e : Edge (Lattice.Site s)) (he : e ∈ enlarge S) :
    separation e.1 o ≤ (coverNumber B S + 1) * (4 * B + 3) := by
  classical
  obtain ⟨y, hy, hnear⟩ := (Finset.mem_filter.mp he).2.1
  have hspan := Corona.extent S B hy ho
  have hsum := separation_triangle e.1 y o
  nlinarith

theorem norm_activity_line_le {n : ℕ} {s : Side} {p : BudgetPoint}
    {A : Activities (G n) s} {i j : ℕ} {m : ℝ}
    (hm : p.supBounds (A.reg i).site (A.reg i).support (A.E i) m)
    (U : Config (G n) s) (hU : Healthy p.threshold (A.reg i).support U)
    (D : Directions (G n) s) (hD : p.dirBound (A.reg i).site D) (hj : j ≤ p.order) :
    ‖iteratedDeriv j (fun z : ℝ => A.E i (increment U (z • D))) 0‖ ≤ m := by
  rw [← YM.Next.Foundations.leftDerivs_diag, zero_smul, YM.Work.G07.at_zero_increment]
  exact hm.2 U hU _ (by simpa only [List.length_replicate]) fun V hV => by
    rw [(List.mem_replicate.mp hV).2]
    exact hD

theorem enlarge_diameter_le {s : Side} (B : ℕ) (S : Support s) :
    sdiam (R := Torus s) (enlarge S) ≤ (coverNumber B S + 1) * (4 * B + 3) := by
  classical
  unfold sdiam
  apply Finset.sup_le
  intro es hes
  obtain ⟨he, he'⟩ := Finset.mem_product.mp hes
  obtain ⟨x, hx, hnear⟩ := (Finset.mem_filter.mp he).2.1
  obtain ⟨y, hy, hnear'⟩ := (Finset.mem_filter.mp he').2.1
  change separation es.1.1 es.2.1 ≤ _
  have hspan := Corona.extent S B hx hy
  have htri := separation_triangle es.1.1 x es.2.1
  have htri' := separation_triangle x y es.2.1
  rw [separation_comm y es.2.1] at htri'
  nlinarith

/-! ### Jet norms along a line

`jn ρ g` is the norm `Σ_{k ≤ 6} ρ^k/k! ‖g^{(k)}(0)‖` of the six-jet of `g` at zero. It is submultiplicative. -/

section Jet

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The weighted norm of the six-jet at zero. -/
noncomputable def jn (ρ : ℝ) (g : ℝ → 𝔸) : ℝ :=
  ∑ k ∈ Finset.range 7, ρ ^ k / (k.factorial : ℝ) * ‖iteratedDeriv k g 0‖

theorem jn_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (g : ℝ → 𝔸) : 0 ≤ jn ρ g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _))
    (norm_nonneg _)

theorem norm_iteratedDeriv_le_jn {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ → 𝔸) {k : ℕ} (hk : k ≤ 6) :
    ‖iteratedDeriv k g 0‖ ≤ k.factorial * ρ⁻¹ ^ k * jn ρ g := by
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : ρ ^ k / (k.factorial : ℝ) * ‖iteratedDeriv k g 0‖ ≤ jn ρ g :=
    Finset.single_le_sum (f := fun k => ρ ^ k / (k.factorial : ℝ) * ‖iteratedDeriv k g 0‖)
      (fun _ _ => mul_nonneg (div_nonneg (pow_nonneg hρ.le _) (Nat.cast_nonneg _)) (norm_nonneg _))
      (Finset.mem_range.mpr (by omega))
  have h2 : 0 < ρ ^ k := pow_pos hρ k
  rw [div_mul_eq_mul_div, div_le_iff₀ hf] at h1
  rw [inv_pow]
  calc _ = (ρ ^ k)⁻¹ * (ρ ^ k * ‖iteratedDeriv k g 0‖) := by field_simp
    _ ≤ (ρ ^ k)⁻¹ * (jn ρ g * k.factorial) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2.le)
    _ = _ := by ring

theorem norm_iteratedDeriv_mul_le {f g : ℝ → 𝔸} (hf : ContDiffAt ℝ 6 f 0) (hg : ContDiffAt ℝ 6 g 0)
    {j : ℕ} (hj : j ≤ 6) :
    ‖iteratedDeriv j (fun z => f z * g z) 0‖ ≤ ∑ k ∈ Finset.range (j + 1),
      (j.choose k : ℝ) * ‖iteratedDeriv k f 0‖ * ‖iteratedDeriv (j - k) g 0‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by decide)
  obtain ⟨s', hs', hgs⟩ := hg.contDiffOn le_rfl (by decide)
  obtain ⟨v, hvs, hv, hav⟩ := mem_nhds_iff.mp (Filter.inter_mem hs hs')
  have hh (u : ℝ → 𝔸) (k : ℕ) :
      ‖iteratedFDerivWithin ℝ k u v 0‖ = ‖iteratedDeriv k u 0‖ := by
    rw [iteratedFDerivWithin_of_isOpen k hv hav, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have := norm_iteratedFDerivWithin_mul_le (hfs.mono (hvs.trans Set.inter_subset_left))
    (hgs.mono (hvs.trans Set.inter_subset_right)) hv.uniqueDiffOn hav
    (show (j : WithTop ℕ∞) ≤ 6 from Nat.cast_le.mpr hj)
  simpa only [hh] using this

theorem jn_mul {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℝ → 𝔸} (hf : ContDiffAt ℝ 6 f 0)
    (hg : ContDiffAt ℝ 6 g 0) : jn ρ (fun z => f z * g z) ≤ jn ρ f * jn ρ g := by
  set x : ℕ → ℝ := fun i => ρ ^ i / (i.factorial : ℝ) * ‖iteratedDeriv i f 0‖ with hx
  set y : ℕ → ℝ := fun i => ρ ^ i / (i.factorial : ℝ) * ‖iteratedDeriv i g 0‖ with hy
  have hx0 : ∀ i, 0 ≤ x i := fun i => mul_nonneg (div_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _))
    (norm_nonneg _)
  have hy0 : ∀ i, 0 ≤ y i := fun i => mul_nonneg (div_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _))
    (norm_nonneg _)
  have step : ∀ k ∈ Finset.range 7, ρ ^ k / (k.factorial : ℝ) *
      ‖iteratedDeriv k (fun z => f z * g z) 0‖ ≤ ∑ i ∈ Finset.range (k + 1), x i * y (k - i) := by
    intro k hk
    have hk6 : k ≤ 6 := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk
    calc _ ≤ ρ ^ k / (k.factorial : ℝ) * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedDeriv i f 0‖ * ‖iteratedDeriv (k - i) g 0‖ :=
          mul_le_mul_of_nonneg_left (norm_iteratedDeriv_mul_le hf hg hk6)
            (div_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hpow : ρ ^ k = ρ ^ i * ρ ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
        simp only [hx, hy]
        rw [Nat.cast_choose ℝ hi', hpow]
        have h1 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h3 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
  calc jn ρ (fun z => f z * g z) ≤ ∑ k ∈ Finset.range 7, ∑ i ∈ Finset.range (k + 1), x i * y (k - i) :=
        Finset.sum_le_sum step
    _ = ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range (7 - i), x i * y j :=
        Finset.sum_range_diag_flip 7 (fun i j => x i * y j)
    _ ≤ ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, x i * y j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) fun j _ _ => mul_nonneg (hx0 i) (hy0 j)
    _ = jn ρ f * jn ρ g := by rw [jn, jn, Finset.sum_mul_sum]

theorem iteratedDeriv_const_ne {c : 𝔸} {k : ℕ} (hk : k ≠ 0) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ => c) x = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_const_of_ne hk]; rfl

theorem jn_const (ρ : ℝ) (c : 𝔸) : jn ρ (fun _ : ℝ => c) = ‖c‖ := by
  unfold jn
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
  · intro k _
    rw [iteratedDeriv_const_ne (Nat.succ_ne_zero k), norm_zero, mul_zero]

theorem iteratedDeriv_exp_smul [CompleteSpace 𝔸] (C : 𝔸) (k : ℕ) :
    iteratedDeriv k (fun z : ℝ => NormedSpace.exp (z • C)) = fun z => NormedSpace.exp (z • C) * C ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) C z).mul_const (C ^ k)
    rw [h.deriv, mul_assoc, ← pow_succ']

theorem jn_exp_smul [CompleteSpace 𝔸] {ρ : ℝ} (hρ : 0 ≤ ρ) (C : 𝔸) :
    jn ρ (fun z : ℝ => NormedSpace.exp (z • C)) ≤ max 1 ‖(1 : 𝔸)‖ * Real.exp (ρ * ‖C‖) := by
  have hν : (1 : ℝ) ≤ max 1 ‖(1 : 𝔸)‖ := le_max_left _ _
  have hterm : ∀ k ∈ Finset.range 7, ρ ^ k / (k.factorial : ℝ) *
      ‖iteratedDeriv k (fun z : ℝ => NormedSpace.exp (z • C)) 0‖ ≤
      max 1 ‖(1 : 𝔸)‖ * ((ρ * ‖C‖) ^ k / (k.factorial : ℝ)) := by
    intro k _
    rw [iteratedDeriv_exp_smul]
    simp only [zero_smul, NormedSpace.exp_zero, one_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc _ ≤ ρ ^ k / (k.factorial : ℝ) * ‖C‖ ^ k :=
            mul_le_mul_of_nonneg_left (norm_pow_le' C hk)
              (div_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _))
        _ = (ρ * ‖C‖) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ _ := by
          have : 0 ≤ (ρ * ‖C‖) ^ k / (k.factorial : ℝ) :=
            div_nonneg (pow_nonneg (mul_nonneg hρ (norm_nonneg _)) _) (Nat.cast_nonneg _)
          nlinarith
  calc _ ≤ ∑ k ∈ Finset.range 7, max 1 ‖(1 : 𝔸)‖ * ((ρ * ‖C‖) ^ k / (k.factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = max 1 ‖(1 : 𝔸)‖ * ∑ k ∈ Finset.range 7, (ρ * ‖C‖) ^ k / (k.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (mul_nonneg hρ (norm_nonneg _)) 7) (by linarith)

end Jet

open scoped Matrix.Norms.Frobenius

section Face

variable (Gg : YM.Gauge)

theorem contDiff_expLine (C : Gg.Mat) :
    ContDiff ℝ ∞ (fun z : ℝ => NormedSpace.exp (z • C)) :=
  (Gg.contDiff_exp.of_le le_top).comp (contDiff_id.smul contDiff_const)

theorem star_expLine (C W : Gg.Mat) (z : ℝ) :
    star (NormedSpace.exp (z • C) * W) = star W * NormedSpace.exp (z • star C) := by
  rw [star_mul, NormedSpace.star_exp, star_smul, show star z = z from rfl]

theorem contDiff_expMul (C W : Gg.Mat) :
    ContDiff ℝ ∞ (fun z : ℝ => NormedSpace.exp (z • C) * W) :=
  (contDiff_expLine Gg C).mul contDiff_const

theorem contDiff_mulExp (C W : Gg.Mat) :
    ContDiff ℝ ∞ (fun z : ℝ => W * NormedSpace.exp (z • C)) :=
  contDiff_const.mul (contDiff_expLine Gg C)

theorem jn_expMul {ρ : ℝ} (hρ : 0 ≤ ρ) (C W : Gg.Mat) :
    jn ρ (fun z : ℝ => NormedSpace.exp (z • C) * W) ≤
      max 1 ‖(1 : Gg.Mat)‖ * Real.exp (ρ * ‖C‖) * ‖W‖ := by
  calc _ ≤ jn ρ (fun z : ℝ => NormedSpace.exp (z • C)) * jn ρ (fun _ : ℝ => W) :=
        jn_mul hρ ((contDiff_expLine Gg C).contDiffAt.of_le (by decide)) contDiffAt_const
    _ ≤ _ := by
        rw [jn_const]
        exact mul_le_mul_of_nonneg_right (jn_exp_smul hρ C) (norm_nonneg _)

theorem jn_mulExp {ρ : ℝ} (hρ : 0 ≤ ρ) (C W : Gg.Mat) :
    jn ρ (fun z : ℝ => W * NormedSpace.exp (z • C)) ≤
      ‖W‖ * (max 1 ‖(1 : Gg.Mat)‖ * Real.exp (ρ * ‖C‖)) := by
  calc _ ≤ jn ρ (fun _ : ℝ => W) * jn ρ (fun z : ℝ => NormedSpace.exp (z • C)) :=
        jn_mul hρ contDiffAt_const ((contDiff_expLine Gg C).contDiffAt.of_le (by decide))
    _ ≤ _ := by
        rw [jn_const]
        exact mul_le_mul_of_nonneg_left (jn_exp_smul hρ C) (norm_nonneg _)

/-- The matrix of a plaquette along a left line: the four link matrices `exp(z C_r) W_r`, two of them
inverted. -/
noncomputable def faceLine (C₁ W₁ C₂ W₂ C₃ W₃ C₄ W₄ : Gg.Mat) (z : ℝ) : Gg.Mat :=
  (NormedSpace.exp (z • C₁) * W₁) * (NormedSpace.exp (z • C₂) * W₂) *
    star (NormedSpace.exp (z • C₃) * W₃) * star (NormedSpace.exp (z • C₄) * W₄)

theorem contDiff_faceLine (C₁ W₁ C₂ W₂ C₃ W₃ C₄ W₄ : Gg.Mat) :
    ContDiff ℝ ∞ (faceLine Gg C₁ W₁ C₂ W₂ C₃ W₃ C₄ W₄) := by
  unfold faceLine
  simp only [star_expLine]
  exact (((contDiff_expMul Gg _ _).mul (contDiff_expMul Gg _ _)).mul
    (contDiff_mulExp Gg _ _)).mul (contDiff_mulExp Gg _ _)

theorem jn_faceLine {ρ c w : ℝ} (hρ : 0 ≤ ρ) (C₁ W₁ C₂ W₂ C₃ W₃ C₄ W₄ : Gg.Mat)
    (hC₁ : ‖C₁‖ ≤ c) (hC₂ : ‖C₂‖ ≤ c) (hC₃ : ‖C₃‖ ≤ c) (hC₄ : ‖C₄‖ ≤ c)
    (hW₁ : ‖W₁‖ ≤ w) (hW₂ : ‖W₂‖ ≤ w) (hW₃ : ‖W₃‖ ≤ w) (hW₄ : ‖W₄‖ ≤ w) :
    jn ρ (faceLine Gg C₁ W₁ C₂ W₂ C₃ W₃ C₄ W₄) ≤
      (max 1 ‖(1 : Gg.Mat)‖ * Real.exp (ρ * c) * w) ^ 4 := by
  set ν := max 1 ‖(1 : Gg.Mat)‖ with hν
  have hν1 : 1 ≤ ν := le_max_left _ _
  have hw : 0 ≤ w := (norm_nonneg _).trans hW₁
  have hexp (C : Gg.Mat) (hc : ‖C‖ ≤ c) : Real.exp (ρ * ‖C‖) ≤ Real.exp (ρ * c) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hρ)
  have h1 : jn ρ (fun z : ℝ => NormedSpace.exp (z • C₁) * W₁) ≤ ν * Real.exp (ρ * c) * w :=
    (jn_expMul Gg hρ C₁ W₁).trans (by
      gcongr)
  have h2 : jn ρ (fun z : ℝ => NormedSpace.exp (z • C₂) * W₂) ≤ ν * Real.exp (ρ * c) * w :=
    (jn_expMul Gg hρ C₂ W₂).trans (by
      gcongr)
  have h3 : jn ρ (fun z : ℝ => star W₃ * NormedSpace.exp (z • star C₃)) ≤ ν * Real.exp (ρ * c) * w :=
    (jn_mulExp Gg hρ (star C₃) (star W₃)).trans (by
      rw [norm_star, norm_star, mul_comm]
      gcongr)
  have h4 : jn ρ (fun z : ℝ => star W₄ * NormedSpace.exp (z • star C₄)) ≤ ν * Real.exp (ρ * c) * w :=
    (jn_mulExp Gg hρ (star C₄) (star W₄)).trans (by
      rw [norm_star, norm_star, mul_comm]
      gcongr)
  have e : faceLine Gg C₁ W₁ C₂ W₂ C₃ W₃ C₄ W₄ = fun z =>
      ((NormedSpace.exp (z • C₁) * W₁) * (NormedSpace.exp (z • C₂) * W₂) *
        (star W₃ * NormedSpace.exp (z • star C₃))) * (star W₄ * NormedSpace.exp (z • star C₄)) := by
    funext z; unfold faceLine; simp only [star_expLine]
  have c1 := (contDiff_expMul Gg C₁ W₁).contDiffAt (x := 0) |>.of_le (show (6 : WithTop ℕ∞) ≤ ∞ by decide)
  have c2 := (contDiff_expMul Gg C₂ W₂).contDiffAt (x := 0) |>.of_le (show (6 : WithTop ℕ∞) ≤ ∞ by decide)
  have c3 := (contDiff_mulExp Gg (star C₃) (star W₃)).contDiffAt (x := 0) |>.of_le (show (6 : WithTop ℕ∞) ≤ ∞ by decide)
  have c4 := (contDiff_mulExp Gg (star C₄) (star W₄)).contDiffAt (x := 0) |>.of_le (show (6 : WithTop ℕ∞) ≤ ∞ by decide)
  have c12 := c1.mul c2
  have c123 := c12.mul c3
  rw [e]
  have b123 := jn_mul hρ c123 c4
  have b12 := jn_mul hρ c12 c3
  have b1 := jn_mul hρ c1 c2
  have hb : 0 ≤ ν * Real.exp (ρ * c) * w := by positivity
  calc _ ≤ _ := b123
    _ ≤ (ν * Real.exp (ρ * c) * w) ^ 3 * (ν * Real.exp (ρ * c) * w) := by
        apply mul_le_mul _ h4 (jn_nonneg hρ _) (by positivity)
        calc _ ≤ _ := b12
          _ ≤ (ν * Real.exp (ρ * c) * w) ^ 2 * (ν * Real.exp (ρ * c) * w) := by
            apply mul_le_mul _ h3 (jn_nonneg hρ _) (by positivity)
            calc _ ≤ _ := b1
              _ ≤ (ν * Real.exp (ρ * c) * w) * (ν * Real.exp (ρ * c) * w) :=
                mul_le_mul h1 h2 (jn_nonneg hρ _) hb
              _ = _ := by ring
    _ = _ := by ring

theorem iteratedDeriv_star (g : ℝ → Gg.Mat) (k : ℕ) :
    iteratedDeriv k (fun z => star (g z)) = fun z => star (iteratedDeriv k g z) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]; exact deriv.star'

theorem jn_star (ρ : ℝ) (g : ℝ → Gg.Mat) : jn ρ (fun z => star (g z)) = jn ρ g := by
  unfold jn
  simp only [iteratedDeriv_star, norm_star]

end Face

theorem jn_lin {E : Type} [NormedRing E] [NormedAlgebra ℝ E] (L : E → ℝ)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hsmul : ∀ (c : ℝ) x, L (c • x) = c * L x)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖L x‖ ≤ C * ‖x‖) {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ℝ → E}
    (hg : ContDiffAt ℝ 6 g 0) : jn ρ (fun z => L (g z)) ≤ C * jn ρ g := by
  let Lc : E →L[ℝ] ℝ := LinearMap.mkContinuous
    ({ toFun := L, map_add' := hadd, map_smul' := fun c x => by simpa using hsmul c x } : E →ₗ[ℝ] ℝ)
    C hC
  have hLc : ‖Lc‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC0 _
  unfold jn
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hk6 : k ≤ 6 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have h := Lc.norm_iteratedFDeriv_comp_left (n := k) (x := 0) hg (Nat.cast_le.mpr hk6)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have hc : 0 ≤ ρ ^ k / (k.factorial : ℝ) := div_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _)
  calc ρ ^ k / (k.factorial : ℝ) * ‖iteratedDeriv k (fun z => L (g z)) 0‖
      ≤ ρ ^ k / (k.factorial : ℝ) * (‖Lc‖ * ‖iteratedDeriv k g 0‖) :=
        mul_le_mul_of_nonneg_left h hc
    _ ≤ ρ ^ k / (k.factorial : ℝ) * (C * ‖iteratedDeriv k g 0‖) := by gcongr
    _ = _ := by ring

theorem exists_bound_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : E →ₗ[ℝ] ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Λ x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC, h⟩ := (LinearMap.toContinuousLinearMap Λ).bound
  exact ⟨C, hC.le, h⟩

section Face

variable (Gg : YM.Gauge)

/-- The real part of the trace is a bounded linear function of a matrix. -/
theorem exists_bound_trace : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Gg.Mat, ‖x.trace.re‖ ≤ C * ‖x‖ :=
  exists_bound_lin (E := Gg.Mat)
    ({ toFun := fun x => x.trace.re, map_add' := fun x y => by simp,
       map_smul' := fun c x => by simp } : Gg.Mat →ₗ[ℝ] ℝ)

theorem jn_scaled_sub_one {H : ℝ → Gg.Mat} (hH : ContDiff ℝ ∞ H) {t m a : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (ha : 0 ≤ a) (h0 : ‖H 0 - 1‖ ≤ m * t)
    (hk : ∀ k, 1 ≤ k → k ≤ 6 → ‖iteratedDeriv k H 0‖ ≤ k.factorial * a * t ^ k) :
    jn 1 (fun z => t⁻¹ • (H z - 1)) ≤ m + 6 * a := by
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ∞ := fun k => by exact_mod_cast le_top
  have hY : ∀ k, 1 ≤ k → iteratedDeriv k (fun z => t⁻¹ • (H z - 1)) 0 = t⁻¹ • iteratedDeriv k H 0 := by
    intro k hk
    have hd : ContDiffAt ℝ k (fun z => H z - 1) 0 :=
      ((hH.sub contDiff_const).contDiffAt).of_le (hle k)
    rw [iteratedDeriv_fun_const_smul hd, iteratedDeriv_fun_sub (hH.contDiffAt.of_le (hle k))
      contDiffAt_const, iteratedDeriv_const_ne (by omega), sub_zero]
  unfold jn
  rw [Finset.sum_range_succ']
  have h6 : ∑ k ∈ Finset.range 6, (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
      ‖iteratedDeriv (k + 1) (fun z => t⁻¹ • (H z - 1)) 0‖ ≤ ∑ k ∈ Finset.range 6, a := by
    apply Finset.sum_le_sum
    intro k hkm
    have hk6 : k + 1 ≤ 6 := Finset.mem_range.mp hkm
    rw [hY (k + 1) (by omega), norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
    have hf : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have := hk (k + 1) (by omega) hk6
    have h1 : t⁻¹ * ‖iteratedDeriv (k + 1) H 0‖ ≤ ((k + 1).factorial : ℝ) * a * t ^ k := by
      calc _ ≤ t⁻¹ * (((k + 1).factorial : ℝ) * a * t ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.mpr ht.le)
        _ = _ := by rw [pow_succ]; field_simp
    calc (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) * (t⁻¹ * ‖iteratedDeriv (k + 1) H 0‖)
        ≤ 1 ^ (k + 1) / ((k + 1).factorial : ℝ) * (((k + 1).factorial : ℝ) * a * t ^ k) := by gcongr
      _ = a * t ^ k := by rw [one_pow]; field_simp
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht1) ha
      _ = a := mul_one a
  have h0' : (1 : ℝ) ^ 0 / ((0).factorial : ℝ) * ‖iteratedDeriv 0 (fun z => t⁻¹ • (H z - 1)) 0‖ ≤ m := by
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
    calc t⁻¹ * ‖H 0 - 1‖ ≤ t⁻¹ * (m * t) := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr ht.le)
      _ = m := by field_simp
  have : ∑ k ∈ Finset.range 6, a = 6 * a := by simp
  linarith

theorem contDiff_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E → ℝ)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hsmul : ∀ (c : ℝ) x, L (c • x) = c * L x)
    {C : ℝ} (hC : ∀ x, ‖L x‖ ≤ C * ‖x‖) : ContDiff ℝ ∞ L :=
  (LinearMap.mkContinuous
    ({ toFun := L, map_add' := hadd, map_smul' := fun c x => by simpa using hsmul c x } :
      E →ₗ[ℝ] ℝ) C hC).contDiff

/-- The squared chord of a matrix, divided by `t²`, as a function of the matrix. -/
noncomputable def psiOf (t : ℝ) (A : Gg.Mat) : ℝ :=
  ((t⁻¹ • (A - 1)) * star (t⁻¹ • (A - 1))).trace.re / (Gg.repDim : ℝ)

theorem psiOf_eq (t : ℝ) (A : Gg.Mat) : psiOf Gg t A = (‖A - 1‖ / Real.sqrt Gg.repDim) ^ 2 / t ^ 2 := by
  unfold psiOf
  rw [← YM.Gauge.frob_sq, norm_smul, norm_inv, Real.norm_eq_abs, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have : (0 : ℝ) < Gg.repDim := Nat.cast_pos.mpr Gg.dimPos
  field_simp
  rw [sq_abs]

theorem exists_psi_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Gg.Mat, ‖x.trace.re / (Gg.repDim : ℝ)‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_trace Gg
  have hd : (0 : ℝ) < Gg.repDim := Nat.cast_pos.mpr Gg.dimPos
  refine ⟨C / Gg.repDim, div_nonneg hC0 hd.le, fun x => ?_⟩
  rw [norm_div, Real.norm_of_nonneg hd.le, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hC x) hd.le

theorem contDiff_star_comp {g : ℝ → Gg.Mat} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => star (g z)) :=
  (starL' ℝ : Gg.Mat ≃L[ℝ] Gg.Mat).contDiff.comp hg

theorem contDiff_psiOf {H : ℝ → Gg.Mat} (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    ContDiff ℝ ∞ (fun z => psiOf Gg t (H z)) := by
  obtain ⟨C, hC0, hC⟩ := exists_psi_bound Gg
  have hY : ContDiff ℝ ∞ (fun z => t⁻¹ • (H z - 1)) := (hH.sub contDiff_const).const_smul _
  have hL := contDiff_lin (E := Gg.Mat) (fun x => x.trace.re / (Gg.repDim : ℝ))
    (fun x y => by simp [add_div]) (fun c x => by simp [mul_div_assoc]) hC
  exact hL.comp (hY.mul (contDiff_star_comp Gg hY))

theorem jn_psiOf {H : ℝ → Gg.Mat} (hH : ContDiff ℝ ∞ H) {t m a C : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (ha : 0 ≤ a) (hm : 0 ≤ m) (h0 : ‖H 0 - 1‖ ≤ m * t) (hC0 : 0 ≤ C)
    (hC : ∀ x : Gg.Mat, ‖x.trace.re / (Gg.repDim : ℝ)‖ ≤ C * ‖x‖)
    (hk : ∀ k, 1 ≤ k → k ≤ 6 → ‖iteratedDeriv k H 0‖ ≤ k.factorial * a * t ^ k) :
    jn 1 (fun z => psiOf Gg t (H z)) ≤ C * (m + 6 * a) ^ 2 := by
  have hY : ContDiff ℝ ∞ (fun z => t⁻¹ • (H z - 1)) := (hH.sub contDiff_const).const_smul _
  have hle : (6 : WithTop ℕ∞) ≤ ∞ := by decide
  have hJ := jn_scaled_sub_one Gg hH ht ht1 ha h0 hk
  have h1 := jn_lin (E := Gg.Mat) (fun x => x.trace.re / (Gg.repDim : ℝ))
    (fun x y => by simp [add_div]) (fun c x => by simp [mul_div_assoc]) hC0 hC (ρ := 1)
    zero_le_one (g := fun z => (t⁻¹ • (H z - 1)) * star (t⁻¹ • (H z - 1)))
    ((hY.mul (contDiff_star_comp Gg hY)).contDiffAt.of_le hle)
  have h2 := jn_mul (ρ := 1) zero_le_one (hY.contDiffAt.of_le hle)
    ((contDiff_star_comp Gg hY).contDiffAt.of_le hle)
  rw [jn_star Gg] at h2
  have hn := jn_nonneg (𝔸 := Gg.Mat) (ρ := 1) zero_le_one (fun z => t⁻¹ • (H z - 1))
  have h3 : jn 1 (fun z => t⁻¹ • (H z - 1)) * jn 1 (fun z => t⁻¹ • (H z - 1)) ≤ (m + 6 * a) ^ 2 := by
    rw [sq]; exact mul_le_mul hJ hJ hn (by linarith)
  calc jn 1 (fun z => psiOf Gg t (H z)) ≤ _ := h1
    _ ≤ C * (m + 6 * a) ^ 2 := mul_le_mul_of_nonneg_left (h2.trans h3) hC0

end Face

/-! ### One plaquette along a left line -/

section Native

variable {Gg : YM.Gauge} {L : ℕ+}

/-- The matrix of a plaquette, from matrices of links. -/
noncomputable def faceMatrix (q : Face (Per L)) (M : Link (Torus L) → Gg.Mat) : Gg.Mat :=
  M (q.1, q.2.val.1) * M (q.1 + step q.2.val.1, q.2.val.2) *
    star (M (q.1 + step q.2.val.2, q.2.val.1)) * star (M (q.1, q.2.val.2))

theorem faceMatrix_eq (q : Face (Per L)) (U : Config Gg L) :
    faceMatrix q (Gg.mat ∘ U) = Gg.mat (faceValue U q) := by
  let a := q.2.val.1
  let b := q.2.val.2
  have ha : q.1 + step a + step b - step a = q.1 + step b := by abel
  have hb : q.1 + step b - step b = q.1 := add_sub_cancel_right _ _
  simp [faceMatrix, faceValue, square, travel, Step.pos_read, Step.neg_read,
    mul_assoc, ← sub_eq_add_neg, ha, hb, a, b]

theorem mat_increment_line (V : Config Gg L) (D : Directions Gg L) (z : ℝ) (l : Edge (Lattice.Site L)) :
    Gg.mat (increment V (z • D) l) = NormedSpace.exp (z • Gg.colorMat (D l)) * Gg.mat (V l) := by
  simp [increment, YM.Gauge.mat_mul, YM.Gauge.mat_lieExp, map_smul]

theorem face_line_eq (V : Config Gg L) (D : Directions Gg L) (q : Face (Per L)) (z : ℝ) :
    Gg.mat (faceValue (increment V (z • D)) q) =
      faceLine Gg (Gg.colorMat (D (q.1, q.2.val.1))) (Gg.mat (V (q.1, q.2.val.1)))
        (Gg.colorMat (D (q.1 + step q.2.val.1, q.2.val.2)))
        (Gg.mat (V (q.1 + step q.2.val.1, q.2.val.2)))
        (Gg.colorMat (D (q.1 + step q.2.val.2, q.2.val.1)))
        (Gg.mat (V (q.1 + step q.2.val.2, q.2.val.1)))
        (Gg.colorMat (D (q.1, q.2.val.2))) (Gg.mat (V (q.1, q.2.val.2))) z := by
  rw [← faceMatrix_eq]
  unfold faceMatrix faceLine
  simp only [Function.comp_apply, mat_increment_line]

end Native

/-! ### The cutoff along a line -/

theorem chi_derivs_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ 6 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    ‖iteratedFDeriv ℝ i chi x‖ ≤ C := by
  have hb (i : Fin 7) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (i : ℕ) chi x‖ ≤ B := by
    have hc := (contDiff_chi.continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr (show ((i : ℕ) : ℕ∞) ≤ ⊤ from le_top))).norm
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuousOn
    exact ⟨max B 0, le_max_right .., fun x hx => (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left ..)⟩
  choose B hB0 hB using hb
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB0 i, fun i hi x hx => ?_⟩
  exact (hB ⟨i, by omega⟩ x hx).trans (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ (⟨i, by omega⟩ : Fin 7)))

theorem jn_chi_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {J : ℝ} (hJ : jn 1 ψ ≤ J)
    (h0 : ψ 0 ∈ Set.Icc (0 : ℝ) 1) {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hC : ∀ i : ℕ, i ≤ 6 → ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i chi x‖ ≤ Cc)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    jn ρ (fun z => chi (ψ z)) ≤ 1 + ρ * (6 * Cc * (1 + 720 * J) ^ 6) := by
  have hJ0 : 0 ≤ J := (jn_nonneg zero_le_one ψ).trans hJ
  set D : ℝ := 1 + 720 * J with hD
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hderiv : ∀ k, 1 ≤ k → k ≤ 6 → ‖iteratedDeriv k ψ 0‖ ≤ D ^ k := by
    intro k hk1 hk6
    have h := norm_iteratedDeriv_le_jn zero_lt_one ψ hk6
    rw [inv_one, one_pow, mul_one] at h
    have hf : (k.factorial : ℝ) ≤ 720 := by
      have : k.factorial ≤ (6).factorial := Nat.factorial_le hk6
      exact_mod_cast this.trans (by decide)
    calc _ ≤ k.factorial * jn 1 ψ := h
      _ ≤ 720 * J := mul_le_mul hf hJ (jn_nonneg zero_le_one ψ) (by norm_num)
      _ ≤ D := by rw [hD]; linarith
      _ ≤ D ^ k := le_self_pow₀ hD1 (by omega)
  have hk : ∀ k, k ≤ 6 → ‖iteratedDeriv k (fun z => chi (ψ z)) 0‖ ≤ k.factorial * Cc * D ^ k := by
    intro k hk6
    have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := k) (N := ∞) contDiff_chi hψ
      (by exact_mod_cast le_top) 0 (C := Cc) (D := D)
      (fun i hi => hC i (hi.trans hk6) _ h0)
      (fun i hi1 hi2 => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hderiv i hi1 (hi2.trans hk6))
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h
  unfold jn
  rw [Finset.sum_range_succ']
  have h0' : ρ ^ 0 / ((0).factorial : ℝ) * ‖iteratedDeriv 0 (fun z => chi (ψ z)) 0‖ ≤ 1 := by
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [Real.norm_of_nonneg (chi_mem _).1]
    exact (chi_mem _).2
  have h6 : ∑ k ∈ Finset.range 6, ρ ^ (k + 1) / ((k + 1).factorial : ℝ) *
      ‖iteratedDeriv (k + 1) (fun z => chi (ψ z)) 0‖ ≤ ∑ k ∈ Finset.range 6, ρ * (Cc * D ^ 6) := by
    apply Finset.sum_le_sum
    intro k hkm
    have hk6 : k + 1 ≤ 6 := Finset.mem_range.mp hkm
    have hf : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc ρ ^ (k + 1) / ((k + 1).factorial : ℝ) * ‖iteratedDeriv (k + 1) (fun z => chi (ψ z)) 0‖
        ≤ ρ ^ (k + 1) / ((k + 1).factorial : ℝ) * (((k + 1).factorial : ℝ) * Cc * D ^ (k + 1)) := by
          gcongr; exact hk _ hk6
      _ = Cc * (ρ * D) ^ (k + 1) := by field_simp; rw [mul_pow]; ring
      _ ≤ Cc * (ρ * D ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ hCc
          calc (ρ * D) ^ (k + 1) = ρ ^ (k + 1) * D ^ (k + 1) := mul_pow _ _ _
            _ ≤ ρ * D ^ 6 := by
              apply mul_le_mul _ (pow_le_pow_right₀ hD1 hk6) (pow_nonneg hD0 _) hρ
              exact pow_le_of_le_one hρ hρ1 (Nat.succ_ne_zero k) |>.trans le_rfl
      _ = ρ * (Cc * D ^ 6) := by ring
  have : ∑ k ∈ Finset.range 6, ρ * (Cc * D ^ 6) = 6 * (ρ * (Cc * D ^ 6)) := by simp
  nlinarith

section Native2

variable {L : ℕ+}

theorem face_cutoff_const (Gg : YM.Gauge) : ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {L : ℕ+} (V : Config Gg L)
    (D : Directions Gg L) (q : Face (Per L)) {t : ℝ}, 0 < t → t ≤ 1 → (∀ l, ‖D l‖ ≤ t) →
    Gg.chord (faceValue V q) ^ 2 ≤ t ^ 2 / 2 → ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 →
    jn ρ (fun z => chi (Gg.chord (faceValue (increment V (z • D)) q) ^ 2 / t ^ 2)) ≤ 1 + ρ * Kc := by
  obtain ⟨Ctr, hCtr0, hCtr⟩ := exists_psi_bound Gg
  obtain ⟨Cc, hCc0, hCc⟩ := chi_derivs_bdd
  have hκ : 0 < Gg.colorScale := Gg.colorScale_pos
  set κ := Gg.colorScale with hκdef
  set ν : ℝ := max 1 ‖(1 : Gg.Mat)‖ with hν
  have hν1 : 1 ≤ ν := le_max_left _ _
  set w : ℝ := Real.sqrt Gg.repDim with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Gg.dimPos)
  set Cf : ℝ := (ν * Real.exp 1 * w) ^ 4 with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set a : ℝ := (max 1 κ) ^ 6 * Cf with ha
  have ha0 : 0 ≤ a := by positivity
  set J : ℝ := Ctr * (w + 6 * a) ^ 2 with hJ
  refine ⟨6 * Cc * (1 + 720 * J) ^ 6, by positivity, ?_⟩
  intro L V D q t ht ht1 hD h0 ρ hρ hρ1
  set H : ℝ → Gg.Mat := fun z => Gg.mat (faceValue (increment V (z • D)) q) with hH
  have hHeq : H = faceLine Gg (Gg.colorMat (D (q.1, q.2.val.1))) (Gg.mat (V (q.1, q.2.val.1)))
        (Gg.colorMat (D (q.1 + step q.2.val.1, q.2.val.2)))
        (Gg.mat (V (q.1 + step q.2.val.1, q.2.val.2)))
        (Gg.colorMat (D (q.1 + step q.2.val.2, q.2.val.1)))
        (Gg.mat (V (q.1 + step q.2.val.2, q.2.val.1)))
        (Gg.colorMat (D (q.1, q.2.val.2))) (Gg.mat (V (q.1, q.2.val.2))) :=
    funext fun z => face_line_eq V D q z
  have hHs : ContDiff ℝ ∞ H := by rw [hHeq]; exact contDiff_faceLine Gg _ _ _ _ _ _ _ _
  have hC : ∀ l, ‖Gg.colorMat (D l)‖ ≤ κ * t := fun l => by
    rw [Gg.colorMat_norm]; exact mul_le_mul_of_nonneg_left (hD l) hκ.le
  have hW : ∀ l, ‖Gg.mat (V l)‖ ≤ w := fun l =>
    (YM.Gauge.unitary_frob (Gg.mat_mul_star (V l))).le
  have hρ0 : 0 < (κ * t)⁻¹ := inv_pos.mpr (mul_pos hκ ht)
  have hjn := jn_faceLine Gg (ρ := (κ * t)⁻¹) (c := κ * t) (w := w) hρ0.le _ _ _ _ _ _ _ _
    (hC (q.1, q.2.val.1)) (hC (q.1 + step q.2.val.1, q.2.val.2))
    (hC (q.1 + step q.2.val.2, q.2.val.1)) (hC (q.1, q.2.val.2))
    (hW (q.1, q.2.val.1)) (hW (q.1 + step q.2.val.1, q.2.val.2))
    (hW (q.1 + step q.2.val.2, q.2.val.1)) (hW (q.1, q.2.val.2))
  rw [← hHeq, inv_mul_cancel₀ (mul_pos hκ ht).ne'] at hjn
  have hk : ∀ k, 1 ≤ k → k ≤ 6 → ‖iteratedDeriv k H 0‖ ≤ k.factorial * a * t ^ k := by
    intro k hk1 hk6
    have h := norm_iteratedDeriv_le_jn hρ0 H hk6
    rw [inv_inv] at h
    calc _ ≤ k.factorial * (κ * t) ^ k * jn (κ * t)⁻¹ H := h
      _ ≤ k.factorial * (κ * t) ^ k * Cf := mul_le_mul_of_nonneg_left hjn (by positivity)
      _ = k.factorial * (κ ^ k * Cf) * t ^ k := by ring
      _ ≤ k.factorial * a * t ^ k := by
          have : κ ^ k * Cf ≤ a := by
            rw [ha]
            apply mul_le_mul_of_nonneg_right _ hCf0
            calc κ ^ k ≤ (max 1 κ) ^ k := pow_le_pow_left₀ hκ.le (le_max_right _ _) _
              _ ≤ (max 1 κ) ^ 6 := pow_le_pow_right₀ (le_max_left _ _) hk6
          gcongr
  have hchord0 : 0 ≤ Gg.chord (faceValue V q) := Gg.chord_nonneg _
  have hchord : Gg.chord (faceValue V q) ≤ t := by
    have : Gg.chord (faceValue V q) ^ 2 ≤ t ^ 2 := h0.trans (by nlinarith [sq_nonneg t])
    exact (pow_le_pow_iff_left₀ hchord0 ht.le two_ne_zero).mp this
  have hH0 : H 0 = Gg.mat (faceValue V q) := by
    simp only [hH, zero_smul, YM.Work.G07.at_zero_increment]
  have hn0 : ‖H 0 - 1‖ ≤ w * t := by
    have : ‖Gg.mat (faceValue V q) - 1‖ = Gg.chord (faceValue V q) * w := by
      unfold YM.Gauge.chord; field_simp; rfl
    rw [hH0, this, mul_comm]
    exact mul_le_mul_of_nonneg_left hchord hw0.le
  have hψ := jn_psiOf Gg hHs ht ht1 ha0 hw0.le hn0 hCtr0 hCtr hk
  have hψeq : (fun z => chi (Gg.chord (faceValue (increment V (z • D)) q) ^ 2 / t ^ 2)) =
      fun z => chi (psiOf Gg t (H z)) := by
    funext z; rw [psiOf_eq]; rfl
  rw [hψeq]
  refine jn_chi_comp (contDiff_psiOf Gg hHs t) hψ ?_ hCc0 hCc hρ hρ1
  rw [psiOf_eq, hH0]
  change (Gg.chord (faceValue V q)) ^ 2 / t ^ 2 ∈ Set.Icc (0 : ℝ) 1
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith [sq_nonneg t]

end Native2

/-! ### The term `E_i · Π χ` along a line -/

theorem jn_prod {ι : Type} [DecidableEq ι] (Q : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ q ∈ Q, ContDiff ℝ ∞ (f q)) {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : ∀ q ∈ Q, jn ρ (f q) ≤ K) :
    jn ρ (fun z => ∏ q ∈ Q, f q z) ≤ K ^ Q.card := by
  induction Q using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [jn_const, norm_one]
  | insert a s ha ih =>
    have hle : (6 : WithTop ℕ∞) ≤ ∞ := by decide
    rw [Finset.card_insert_of_notMem ha, pow_succ']
    have hs : ContDiff ℝ ∞ (fun z => ∏ q ∈ s, f q z) :=
      contDiff_prod fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have h1 : jn ρ (fun z => ∏ q ∈ insert a s, f q z) =
        jn ρ (fun z => f a z * ∏ q ∈ s, f q z) := by
      congr 1; funext z; rw [Finset.prod_insert ha]
    rw [h1]
    refine (jn_mul hρ ((hf a (Finset.mem_insert_self _ _)).contDiffAt.of_le hle)
      (hs.contDiffAt.of_le hle)).trans ?_
    have hKa := hK a (Finset.mem_insert_self _ _)
    have hKs := ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))
      (fun q hq => hK q (Finset.mem_insert_of_mem hq))
    exact mul_le_mul hKa hKs (jn_nonneg hρ _) ((jn_nonneg hρ _).trans hKa)

theorem jn_le_of_bound {E : ℝ → ℝ} {m ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : ∀ k, k ≤ 6 → ‖iteratedDeriv k E 0‖ ≤ m) (hm : 0 ≤ m) : jn ρ E ≤ m * Real.exp 1 := by
  unfold jn
  calc _ ≤ ∑ k ∈ Finset.range 7, m * (ρ ^ k / (k.factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk6 : k ≤ 6 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hb k hk6) (div_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _))
    _ = m * ∑ k ∈ Finset.range 7, ρ ^ k / (k.factorial : ℝ) := by rw [Finset.mul_sum]
    _ ≤ m * Real.exp ρ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hρ 7) hm
    _ ≤ m * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hρ1) hm

theorem one_add_pow_le_exp {K : ℝ} (hK : 0 ≤ K) (M : ℕ) :
    (1 + (1 + (M : ℝ))⁻¹ * K) ^ M ≤ Real.exp K := by
  have hM : (0 : ℝ) < 1 + M := by positivity
  have h1 : 1 + (1 + (M : ℝ))⁻¹ * K ≤ Real.exp ((1 + (M : ℝ))⁻¹ * K) := by
    linarith [Real.add_one_le_exp ((1 + (M : ℝ))⁻¹ * K)]
  calc _ ≤ (Real.exp ((1 + (M : ℝ))⁻¹ * K)) ^ M :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp (M * ((1 + (M : ℝ))⁻¹ * K)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp K := by
        apply Real.exp_le_exp.mpr
        have : (M : ℝ) * (1 + (M : ℝ))⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hM]; linarith
        calc (M : ℝ) * ((1 + (M : ℝ))⁻¹ * K) = ((M : ℝ) * (1 + (M : ℝ))⁻¹) * K := by ring
          _ ≤ 1 * K := mul_le_mul_of_nonneg_right this hK
          _ = K := one_mul K

open Classical in
/-- The plaquettes which touch a support. -/
noncomputable def faceSet {L : ℕ+} (S : Support L) : Finset (Face (Per L)) :=
  Finset.univ.filter fun q => ¬ Disjoint (touched q) S

theorem ETerm_eq {n : ℕ} {L : ℕ+} (A : Activities (G n) L) (t : ℝ) (i : ℕ) (U : Config (G n) L) :
    ETerm A t i U = A.E i U * ∏ q ∈ faceSet (A.reg i).support,
      chi ((G n).chord (faceValue U q) ^ 2 / t ^ 2) := by
  classical
  unfold ETerm faceSet
  rfl

theorem chord_line_eq {Gg : YM.Gauge} {L : ℕ+} (V : Config Gg L) (D : Directions Gg L) (q : Face (Per L))
    (t z : ℝ) : Gg.chord (faceValue (increment V (z • D)) q) ^ 2 / t ^ 2 =
      psiOf Gg t (Gg.mat (faceValue (increment V (z • D)) q)) := by
  rw [psiOf_eq]; rfl

theorem contDiff_face_line {Gg : YM.Gauge} {L : ℕ+} (V : Config Gg L) (D : Directions Gg L)
    (q : Face (Per L)) :
    ContDiff ℝ ∞ (fun z : ℝ => Gg.mat (faceValue (increment V (z • D)) q)) := by
  have : (fun z : ℝ => Gg.mat (faceValue (increment V (z • D)) q)) = faceLine Gg
      (Gg.colorMat (D (q.1, q.2.val.1))) (Gg.mat (V (q.1, q.2.val.1)))
      (Gg.colorMat (D (q.1 + step q.2.val.1, q.2.val.2))) (Gg.mat (V (q.1 + step q.2.val.1, q.2.val.2)))
      (Gg.colorMat (D (q.1 + step q.2.val.2, q.2.val.1))) (Gg.mat (V (q.1 + step q.2.val.2, q.2.val.1)))
      (Gg.colorMat (D (q.1, q.2.val.2))) (Gg.mat (V (q.1, q.2.val.2))) :=
    funext fun z => face_line_eq V D q z
  rw [this]; exact contDiff_faceLine Gg _ _ _ _ _ _ _ _

theorem contDiff_cutoff_line {Gg : YM.Gauge} {L : ℕ+} (V : Config Gg L) (D : Directions Gg L)
    (q : Face (Per L)) (t : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ => chi (Gg.chord (faceValue (increment V (z • D)) q) ^ 2 / t ^ 2)) := by
  simp only [chord_line_eq]
  exact contDiff_chi.comp (contDiff_psiOf Gg (contDiff_face_line V D q) t)

theorem eterm_line_jn (n : ℕ) : ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {L : ℕ+} {p : BudgetPoint}
    {A : Activities (G n) L} {i : ℕ} {m : ℝ}, p.Regular (A.reg i).support (A.E i) →
    p.supBounds (A.reg i).site (A.reg i).support (A.E i) m →
    ∀ (V : Config (G n) L) (D : Directions (G n) L), (∀ l, ‖D l‖ ≤ p.threshold) →
    ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 →
    jn ρ (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) ≤
      m * Real.exp 1 * (1 + ρ * Kc) ^ (faceSet (A.reg i).support).card := by
  classical
  obtain ⟨Kc, hKc0, hKc⟩ := face_cutoff_const (G n)
  refine ⟨Kc, hKc0, ?_⟩
  intro L p A i m hreg hm V D hD ρ hρ hρ1
  have ht := p.threshold_pos
  have ht1 := p.threshold_le
  have hm0 := hm.1
  have hrhs : 0 ≤ m * Real.exp 1 * (1 + ρ * Kc) ^ (faceSet (A.reg i).support).card := by positivity
  by_cases hall : ∀ q ∈ faceSet (A.reg i).support,
      (G n).chord (faceValue V q) ^ 2 ≤ p.threshold ^ 2 / 2
  · -- the field is healthy and every cutoff is in its active region
    have hh : Healthy p.threshold (A.reg i).support V := by
      unfold Healthy
      rw [Finset.disjoint_left]
      intro x hx hflag
      obtain ⟨q, hq, hlt⟩ := (flags_spec p.threshold V x).mp hflag
      have hq' : q ∈ faceSet (A.reg i).support :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp h hq hx⟩
      have h1 := hall q hq'
      have h2 : (G n).chord (faceValue V q) ≤ p.threshold := by
        have : (G n).chord (faceValue V q) ^ 2 ≤ p.threshold ^ 2 :=
          h1.trans (by nlinarith [sq_nonneg p.threshold])
        exact (pow_le_pow_iff_left₀ ((G n).chord_nonneg _) ht.le two_ne_zero).mp this
      linarith
    have hD' : p.dirBound (A.reg i).site D := fun l =>
      (hD l).trans (le_mul_of_one_le_right ht.le
        (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    have hEb : ∀ k, k ≤ 6 → ‖iteratedDeriv k (fun z : ℝ => A.E i (increment V (z • D))) 0‖ ≤ m :=
      fun k hk => norm_activity_line_le hm V hh D hD' (hk.trans p.order_ge)
    have hEs : ContDiffAt ℝ 6 (fun z : ℝ => A.E i (increment V (z • D))) 0 := by
      have h1 : ContDiffAt ℝ 6 (fun v => A.E i (increment V v)) ((fun z : ℝ => z • D) 0) := by
        simpa using (hreg.smooth V hh).of_le
          (show ((6 : ℕ) : WithTop ℕ∞) ≤ p.order from Nat.cast_le.mpr p.order_ge)
      exact ContDiffAt.comp (g := fun v => A.E i (increment V v)) (f := fun z : ℝ => z • D) 0 h1
        ((contDiff_id.smul contDiff_const).contDiffAt)
    have hfs : ∀ q ∈ faceSet (A.reg i).support, ContDiff ℝ ∞
        (fun z : ℝ => chi ((G n).chord (faceValue (increment V (z • D)) q) ^ 2 / p.threshold ^ 2)) :=
      fun q _ => contDiff_cutoff_line V D q _
    have hPi := jn_prod (faceSet (A.reg i).support) _ hfs hρ
      (K := 1 + ρ * Kc) (fun q hq => hKc V D q ht ht1 hD (hall q hq) hρ hρ1)
    have hPs : ContDiff ℝ ∞ (fun z : ℝ => ∏ q ∈ faceSet (A.reg i).support,
        chi ((G n).chord (faceValue (increment V (z • D)) q) ^ 2 / p.threshold ^ 2)) :=
      contDiff_prod hfs
    have hle : (6 : WithTop ℕ∞) ≤ ∞ := by decide
    have hF : (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) = fun z =>
        A.E i (increment V (z • D)) * ∏ q ∈ faceSet (A.reg i).support,
          chi ((G n).chord (faceValue (increment V (z • D)) q) ^ 2 / p.threshold ^ 2) :=
      funext fun z => ETerm_eq A _ i _
    rw [hF]
    refine (jn_mul hρ hEs (hPs.contDiffAt.of_le hle)).trans ?_
    exact mul_le_mul (jn_le_of_bound hρ hρ1 hEb hm0) hPi (jn_nonneg hρ _)
      (by positivity)
  · push Not at hall
    obtain ⟨q, hq, hbig⟩ := hall
    have hcont : Continuous (fun z : ℝ =>
        (G n).chord (faceValue (increment V (z • D)) q) ^ 2 / p.threshold ^ 2) := by
      simp only [chord_line_eq]
      exact (contDiff_psiOf (G n) (contDiff_face_line V D q) p.threshold).continuous
    have h0 : (1 / 2 : ℝ) < (G n).chord (faceValue (increment V ((0 : ℝ) • D)) q) ^ 2 / p.threshold ^ 2 := by
      rw [zero_smul, YM.Work.G07.at_zero_increment, lt_div_iff₀ (by positivity)]
      linarith
    have hev : ∀ᶠ z in nhds (0 : ℝ),
        (1 / 2 : ℝ) < (G n).chord (faceValue (increment V (z • D)) q) ^ 2 / p.threshold ^ 2 :=
      hcont.continuousAt.eventually (lt_mem_nhds h0)
    have hzero : (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) =ᶠ[nhds 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hev] with z hz
      rw [ETerm_eq, Finset.prod_eq_zero hq (chi_of_ge hz.le), mul_zero]
    have : jn ρ (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) = 0 := by
      unfold jn
      apply Finset.sum_eq_zero
      intro k _
      rw [hzero.iteratedDeriv_eq k]
      rcases k with _ | k
      · simp
      · rw [iteratedDeriv_const_ne (Nat.succ_ne_zero k)]; simp
    rw [this]; exact hrhs

theorem eterm_line_bound (n : ℕ) : ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ {L : ℕ+} {p : BudgetPoint}
    {A : Activities (G n) L} {i : ℕ} {m : ℝ}, p.Regular (A.reg i).support (A.E i) →
    p.supBounds (A.reg i).site (A.reg i).support (A.E i) m →
    ∀ (V : Config (G n) L) (D : Directions (G n) L), (∀ l, ‖D l‖ ≤ p.threshold) →
    ∀ j : ℕ, j ≤ 6 →
    ‖iteratedDeriv j (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) 0‖ ≤
      j.factorial * Kt * (1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * m := by
  obtain ⟨Kc, hKc0, hKc⟩ := eterm_line_jn n
  refine ⟨Real.exp 1 * Real.exp Kc, by positivity, ?_⟩
  intro L p A i m hreg hm V D hD j hj
  set M : ℕ := (faceSet (A.reg i).support).card
  have hM : (0 : ℝ) < 1 + M := by positivity
  have hρ : 0 < (1 + (M : ℝ))⁻¹ := inv_pos.mpr hM
  have hρ1 : (1 + (M : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  have h1 := norm_iteratedDeriv_le_jn hρ (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) hj
  have h2 := hKc hreg hm V D hD hρ.le hρ1
  have h3 := one_add_pow_le_exp hKc0 M
  rw [inv_inv] at h1
  have hm0 := hm.1
  calc _ ≤ _ := h1
    _ ≤ j.factorial * (1 + (M : ℝ)) ^ j * (m * Real.exp 1 * Real.exp Kc) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ _ := h2
          _ ≤ m * Real.exp 1 * Real.exp Kc := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem increments_add' {Gg : YM.Gauge} {L : ℕ+} (U : Config Gg L) (A : Directions Gg L) (s t : ℝ) :
    increment (increment U (t • A)) (s • A) = increment U ((s + t) • A) := by
  funext i
  apply Gg.mat_injective
  simp only [increment, Gg.mat_mul, Pi.smul_apply, Gg.mat_lieExp, map_smul, add_smul, map_add,
    ← mul_assoc]
  apply congr_arg (fun x => x * Gg.mat (U i))
  exact (NormedSpace.exp_add_of_commute
    (((Commute.refl (Gg.colorMat (A i))).smul_left s).smul_right t)).symm

theorem eterm_line_at {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L} {i : ℕ}
    (hreg : p.Regular (A.reg i).support (A.E i)) (V : Config (G n) L) (D : Directions (G n) L) :
    ContDiffAt ℝ 6 (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) 0 := by
  classical
  have ht := p.threshold_pos
  have hle : (6 : WithTop ℕ∞) ≤ ∞ := by decide
  have hF : (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) = fun z =>
      A.E i (increment V (z • D)) * ∏ q ∈ faceSet (A.reg i).support,
        chi ((G n).chord (faceValue (increment V (z • D)) q) ^ 2 / p.threshold ^ 2) :=
    funext fun z => ETerm_eq A _ i _
  rw [hF]
  by_cases hall : ∀ q ∈ faceSet (A.reg i).support,
      (G n).chord (faceValue V q) ^ 2 ≤ p.threshold ^ 2 / 2
  · have hh : Healthy p.threshold (A.reg i).support V := by
      unfold Healthy
      rw [Finset.disjoint_left]
      intro x hx hflag
      obtain ⟨q, hq, hlt⟩ := (flags_spec p.threshold V x).mp hflag
      have hq' : q ∈ faceSet (A.reg i).support :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp h hq hx⟩
      have h1 := hall q hq'
      have h2 : (G n).chord (faceValue V q) ≤ p.threshold := by
        have : (G n).chord (faceValue V q) ^ 2 ≤ p.threshold ^ 2 :=
          h1.trans (by nlinarith [sq_nonneg p.threshold])
        exact (pow_le_pow_iff_left₀ ((G n).chord_nonneg _) ht.le two_ne_zero).mp this
      linarith
    have hEs : ContDiffAt ℝ 6 (fun z : ℝ => A.E i (increment V (z • D))) 0 := by
      have h1 : ContDiffAt ℝ 6 (fun v => A.E i (increment V v)) ((fun z : ℝ => z • D) 0) := by
        simpa using (hreg.smooth V hh).of_le
          (show ((6 : ℕ) : WithTop ℕ∞) ≤ p.order from Nat.cast_le.mpr p.order_ge)
      exact ContDiffAt.comp (g := fun v => A.E i (increment V v)) (f := fun z : ℝ => z • D) 0 h1
        ((contDiff_id.smul contDiff_const).contDiffAt)
    exact hEs.mul ((contDiff_prod fun q _ => contDiff_cutoff_line V D q _).contDiffAt.of_le hle)
  · push Not at hall
    obtain ⟨q, hq, hbig⟩ := hall
    have hcont : Continuous (fun z : ℝ =>
        (G n).chord (faceValue (increment V (z • D)) q) ^ 2 / p.threshold ^ 2) := by
      simp only [chord_line_eq]
      exact (contDiff_psiOf (G n) (contDiff_face_line V D q) p.threshold).continuous
    have h0 : (1 / 2 : ℝ) < (G n).chord (faceValue (increment V ((0 : ℝ) • D)) q) ^ 2 /
        p.threshold ^ 2 := by
      rw [zero_smul, YM.Work.G07.at_zero_increment, lt_div_iff₀ (by positivity)]
      linarith
    have hev : ∀ᶠ z in nhds (0 : ℝ),
        (1 / 2 : ℝ) < (G n).chord (faceValue (increment V (z • D)) q) ^ 2 / p.threshold ^ 2 :=
      hcont.continuousAt.eventually (lt_mem_nhds h0)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hev] with z hz
    rw [Finset.prod_eq_zero hq (chi_of_ge hz.le), mul_zero]

theorem eterm_line_contDiff {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L} {i : ℕ}
    (hreg : p.Regular (A.reg i).support (A.E i)) (V : Config (G n) L) (D : Directions (G n) L) :
    ContDiff ℝ 6 (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have h := eterm_line_at hreg (increment V (s • D)) D
  have heq : (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) =
      fun z => (fun w : ℝ => ETerm A p.threshold i (increment (increment V (s • D)) (w • D))) (z - s) := by
    funext z
    simp only [increments_add', sub_add_cancel]
  rw [heq]
  exact ContDiffAt.comp (g := fun w : ℝ => ETerm A p.threshold i (increment (increment V (s • D)) (w • D)))
    (f := fun z : ℝ => z - s) s (by simpa using h) (contDiff_id.sub contDiff_const).contDiffAt

theorem eterm_line_shift {n : ℕ} {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L} {i : ℕ}
    (V : Config (G n) L) (D : Directions (G n) L) (s : ℝ) (k : ℕ) :
    iteratedDeriv k (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) s =
      iteratedDeriv k (fun w : ℝ => ETerm A p.threshold i (increment (increment V (s • D)) (w • D))) 0 := by
  have heq : (fun z : ℝ => ETerm A p.threshold i (increment V (z • D))) =
      fun z => (fun w : ℝ => ETerm A p.threshold i (increment (increment V (s • D)) (w • D))) (z - s) := by
    funext z
    simp only [increments_add', sub_add_cancel]
  rw [heq]
  have := congrFun (iteratedDeriv_comp_sub_const (n := k) (s := s)
    (f := fun w : ℝ => ETerm A p.threshold i (increment (increment V (s • D)) (w • D)))) s
  simpa using this

/-! ### The chart as a left line -/

/-- The native directions of a chart vector (zero outside `X`). -/
noncomputable def nativeChartMap {n : ℕ} {L : ℕ+} (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) : (X → Lie (n + 2)) →L[ℝ] Directions (G n) L :=
  ContinuousLinearMap.pi fun l =>
    if h : l ∈ X then e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj ⟨l, h⟩) else 0

theorem read_chart {n : ℕ} {L : ℕ+} (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2))
    (he : ∀ c, fromEl ((G n).lieExp c) = expSU (e c))
    (U : Field (Torus L) (SU (n + 2))) (a : X → Lie (n + 2)) :
    read (expMul (extendZero X a) U) = increment (read U) (nativeChartMap X e a) := by
  classical
  have hexp (c : (G n).Color) : (G n).lieExp c = toEl (expSU (e c)) :=
    congrArg toEl (he c)
  funext l
  change toEl (expSU (extendZero X a l) * U l) =
    (G n).lieExp (nativeChartMap X e a l) * toEl (U l)
  rw [toEl_mul, hexp]
  congr 2
  by_cases hl : l ∈ X
  · simp [nativeChartMap, extendZero, hl]
  · simp [nativeChartMap, extendZero, hl]

theorem nativeChartMap_norm {n : ℕ} {L : ℕ+} (X : Finset (Link (Torus L)))
    (e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2)) (x : X → Lie (n + 2)) (hx : ‖x‖ ≤ 1)
    (l : Edge (Lattice.Site L)) : ‖nativeChartMap X e x l‖ ≤ 1 := by
  by_cases hl : l ∈ X
  · simpa [nativeChartMap, hl] using (norm_le_pi_norm x ⟨l, hl⟩).trans hx
  · simp [nativeChartMap, hl]

theorem derivX_le (n : ℕ) (coordinates : T0c.Stmt) : ∃ Kd : ℝ, 0 ≤ Kd ∧ ∀ {L : ℕ+}
    {p : BudgetPoint} {A : Activities (G n) L}, (∀ i, p.Regular (A.reg i).support (A.E i)) →
    ∀ {b : ℕ → ℝ}, (∀ i, p.supBounds (A.reg i).site (A.reg i).support (A.E i) (b i)) →
    (∀ j, j ≤ 6 → Summable fun i => (1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * b i) →
    ∀ (X : Finset (Link (Torus L))), IsCk 6 (ECore A p.threshold X) X →
    ∀ (U : Field (Torus L) (SU (n + 2))) (j : ℕ), j ≤ 6 →
      (p.threshold / 2) ^ j * ‖derivX (ECore A p.threshold X) X U j‖ ≤
        Kd * ∑' i : {i : ℕ // enlarge (A.reg i).support = X},
          (1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ j * b i.1 := by
  classical
  obtain ⟨eqv, _, hexp⟩ := coordinates n
  obtain ⟨Kt, hKt0, hKt⟩ := eterm_line_bound n
  have hpc : ∀ j : ℕ, 0 ≤ YM.Planned.AtomRegular.polarCost j * (j.factorial : ℝ) := fun j =>
    mul_nonneg (zero_le_one.trans (YM.Planned.AtomRegular.polar_one j)) (Nat.cast_nonneg _)
  refine ⟨Kt * ∑ j ∈ Finset.range 7, YM.Planned.AtomRegular.polarCost j * (j.factorial : ℝ),
    mul_nonneg hKt0 (Finset.sum_nonneg fun j _ => hpc j), ?_⟩
  intro L p A hreg b hb hsum X hX U j hj
  have ht := p.threshold_pos
  have hb0 : ∀ i, 0 ≤ b i := fun i => (hb i).1
  set t := p.threshold with htdef
  set S : ℝ := ∑' i : {i : ℕ // enlarge (A.reg i).support = X},
    (1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ j * b i.1 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun i => mul_nonneg (by positivity) (hb0 _)
  have hs : ContDiffAt ℝ j (chart (ECore A t X) X U) 0 :=
    (hX U).of_le (Nat.cast_le.mpr hj)
  have hdiag : ∀ x : X → Lie (n + 2), ‖x‖ ≤ 1 →
      ‖YM.Tensor.diagonal (iteratedFDeriv ℝ j (chart (ECore A t X) X U) 0) x‖ ≤
        t⁻¹ ^ j * (j.factorial * Kt * S) := by
    intro x hx
    set Dx : Directions (G n) L := t • nativeChartMap X eqv x with hDxdef
    have hDx : ∀ l, ‖Dx l‖ ≤ t := by
      intro l
      simp only [hDxdef, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_of_le_one_right ht.le (nativeChartMap_norm X eqv x hx l)
    obtain ⟨g, hgdef⟩ : ∃ g : {i : ℕ // enlarge (A.reg i).support = X} → ℝ → ℝ, ∀ i s,
        g i s = ETerm A t i.1 (increment (read U) (s • Dx)) := ⟨fun i s => _, fun _ _ => rfl⟩
    obtain ⟨v, hvdef⟩ : ∃ v : ℕ → {i : ℕ // enlarge (A.reg i).support = X} → ℝ, ∀ k i,
        v k i = (k.factorial : ℝ) * Kt * ((1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ k * b i.1) :=
      ⟨fun k i => _, fun _ _ => rfl⟩
    have hline : ∀ s : ℝ, chart (ECore A t X) X U (s • (t • x)) = ∑' i, g i s := by
      intro s
      simp only [hgdef]
      change ECore A t X (expMul (extendZero X (s • (t • x))) U) = _
      unfold ECore EX
      rw [read_chart X eqv hexp U, map_smul, map_smul]
    have hg_smooth : ∀ i, ContDiff ℝ ((6 : ℕ∞) : WithTop ℕ∞) (g i) := fun i => by
      have : g i = fun s : ℝ => ETerm A t i.1 (increment (read U) (s • Dx)) := funext (hgdef i)
      rw [this]
      exact eterm_line_contDiff (hreg i.1) (read U) Dx
    have hsm : ∀ k : ℕ, (k : ℕ∞) ≤ 6 → Summable (v k) := by
      intro k hk
      have hk6 : k ≤ 6 := by exact_mod_cast hk
      have : v k = fun i => (k.factorial : ℝ) * Kt * ((1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ k * b i.1) :=
        funext (hvdef k)
      rw [this]
      exact ((hsum k hk6).subtype _).mul_left _
    have hbd : ∀ (k : ℕ) (i : {i : ℕ // enlarge (A.reg i).support = X}) (y : ℝ), (k : ℕ∞) ≤ 6 →
        ‖iteratedFDeriv ℝ k (g i) y‖ ≤ v k i := by
      intro k i y hk
      have hk6 : k ≤ 6 := by exact_mod_cast hk
      have hgi : g i = fun s : ℝ => ETerm A t i.1 (increment (read U) (s • Dx)) := funext (hgdef i)
      rw [hvdef, hgi, norm_iteratedFDeriv_eq_norm_iteratedDeriv, eterm_line_shift]
      have := hKt (hreg i.1) (hb i.1) (increment (read U) (y • Dx)) Dx hDx k hk6
      calc _ ≤ _ := this
        _ = _ := by ring
    have htsum : iteratedFDeriv ℝ j (fun y => ∑' i, g i y) 0 = ∑' i, iteratedFDeriv ℝ j (g i) 0 :=
      iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := 6) hg_smooth hsm hbd (by exact_mod_cast hj) 0
    have hnorm : ‖iteratedDeriv j (fun s : ℝ => chart (ECore A t X) X U (s • (t • x))) 0‖ ≤
        j.factorial * Kt * S := by
      have h1 : (fun s : ℝ => chart (ECore A t X) X U (s • (t • x))) = fun y => ∑' i, g i y :=
        funext hline
      rw [h1, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, htsum]
      refine (tsum_of_norm_bounded (hsm j (by exact_mod_cast hj)).hasSum
        (fun i => hbd j i 0 (by exact_mod_cast hj))).trans ?_
      have : ∑' i, v j i = j.factorial * Kt * S := by
        simp only [hvdef, hSdef]
        rw [tsum_mul_left]
      rw [this]
    have hb' : ‖YM.Tensor.diagonal (iteratedFDeriv ℝ j (chart (ECore A t X) X U) 0) (t • x)‖ ≤
        j.factorial * Kt * S := by
      rw [← YM.Next.Foundations.iteratedDeriv_on_line hs]; exact hnorm
    rw [YM.Tensor.homogeneous, norm_smul, Real.norm_of_nonneg (pow_nonneg ht.le _)] at hb'
    calc _ = t⁻¹ ^ j * (t ^ j * ‖YM.Tensor.diagonal (iteratedFDeriv ℝ j (chart (ECore A t X) X U) 0) x‖) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb' (pow_nonneg (inv_nonneg.mpr ht.le) _)
  have hC0 : 0 ≤ t⁻¹ ^ j * (j.factorial * Kt * S) := by positivity
  have hop := YM.Planned.AtomRegular.op_polar (YM.Analysis.sym_Jet hs) hC0 hdiag
  have hpj : YM.Planned.AtomRegular.polarCost j * (j.factorial : ℝ) ≤
      ∑ k ∈ Finset.range 7, YM.Planned.AtomRegular.polarCost k * (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k => YM.Planned.AtomRegular.polarCost k * (k.factorial : ℝ))
      (fun k _ => hpc k) (Finset.mem_range.mpr (by omega))
  change (t / 2) ^ j * ‖iteratedFDeriv ℝ j (chart (ECore A t X) X U) 0‖ ≤ _
  have hpc0 : 0 ≤ YM.Planned.AtomRegular.polarCost j :=
    zero_le_one.trans (YM.Planned.AtomRegular.polar_one j)
  calc (t / 2) ^ j * ‖iteratedFDeriv ℝ j (chart (ECore A t X) X U) 0‖
      ≤ (t / 2) ^ j * (YM.Planned.AtomRegular.polarCost j * (t⁻¹ ^ j * (j.factorial * Kt * S))) :=
        mul_le_mul_of_nonneg_left hop (by positivity)
    _ = (1 / 2) ^ j * ((YM.Planned.AtomRegular.polarCost j * (j.factorial : ℝ)) * (Kt * S)) := by
        have h12 : (t / 2) ^ j * t⁻¹ ^ j = (1 / 2) ^ j := by
          rw [← mul_pow]; congr 1; field_simp
        calc _ = ((t / 2) ^ j * t⁻¹ ^ j) *
              (YM.Planned.AtomRegular.polarCost j * (j.factorial * Kt * S)) := by ring
          _ = _ := by rw [h12]; ring
    _ ≤ 1 * ((YM.Planned.AtomRegular.polarCost j * (j.factorial : ℝ)) * (Kt * S)) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num))
          (mul_nonneg (hpc j) (mul_nonneg hKt0 hS0))
    _ ≤ (∑ k ∈ Finset.range 7, YM.Planned.AtomRegular.polarCost k * (k.factorial : ℝ)) * (Kt * S) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hpj (mul_nonneg hKt0 hS0)
    _ = _ := by ring

/-! ### Geometry of the supports -/

theorem touched_base {L : ℕ+} (q : Face (Per L)) {y : Lattice.Site L} (hy : y ∈ touched q) :
    q.1 ∈ ({y, y - step q.2.val.1, y - step q.2.val.1 - step q.2.val.2, y - step q.2.val.2} :
      Finset (Lattice.Site L)) := by
  unfold touched at hy
  simp only [visits, square, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Step.vec_pos, Step.vec_neg] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hy with h | h | h | h | h
  · left; rw [h]
  · right; left; rw [h]; abel
  · right; right; left; rw [h]; abel
  · right; right; right; rw [h]; abel
  · left; rw [h]; abel

theorem faces_at_card {L : ℕ+} (y : Lattice.Site L) :
    (Finset.univ.filter fun q : Face (Per L) => y ∈ touched q).card ≤
      4 * Fintype.card PlaqAxes := by
  classical
  let T : PlaqAxes → Finset (Face (Per L)) := fun ab =>
    ({y, y - step ab.1.1, y - step ab.1.1 - step ab.1.2, y - step ab.1.2} :
      Finset (Lattice.Site L)).image (fun base => (base, ab))
  have hsub : (Finset.univ.filter fun q : Face (Per L) => y ∈ touched q) ⊆
      Finset.univ.biUnion T := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    refine Finset.mem_biUnion.mpr ⟨q.2, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨q.1, touched_base q hq', rfl⟩
  have h4 : ∀ ab : PlaqAxes, (T ab).card ≤ 4 := by
    intro ab
    refine Finset.card_image_le.trans ?_
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))
  calc _ ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ ab : PlaqAxes, (T ab).card := Finset.card_biUnion_le
    _ ≤ ∑ ab : PlaqAxes, 4 := Finset.sum_le_sum fun ab _ => h4 ab
    _ = 4 * Fintype.card PlaqAxes := by simp [mul_comm]

theorem faceSet_card_le {L : ℕ+} (S : Support L) :
    (faceSet S).card ≤ 4 * Fintype.card PlaqAxes * S.card := by
  classical
  have hsub : faceSet S ⊆ S.biUnion (fun y => Finset.univ.filter fun q : Face (Per L) => y ∈ touched q) := by
    intro q hq
    have h := (Finset.mem_filter.mp hq).2
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.mem_biUnion.mpr ⟨y, hy2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ S, (Finset.univ.filter fun q : Face (Per L) => y ∈ touched q).card := Finset.card_biUnion_le
    _ ≤ ∑ y ∈ S, 4 * Fintype.card PlaqAxes := Finset.sum_le_sum fun y _ => faces_at_card y
    _ = _ := by simp [mul_comm]

/-! ### Real inequalities of the sum -/

theorem exp_poly_bound {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (k : ℕ) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ z : ℝ, 0 ≤ z → (1 + z * c) ^ k ≤ d * Real.exp (u * z) := by
  set D : ℝ := 1 + c / u + 1 / u with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D ^ k * k.factorial * Real.exp 1, by positivity, fun z hz => ?_⟩
  have hv : 1 + z * c ≤ D * (u * z + 1) := by
    have h1 : D * (u * z + 1) = u * z + 1 + c * z + c / u + z / u * 0 + z + 1 / u := by
      rw [hD]; field_simp; ring
    have : 0 ≤ u * z := by positivity
    have : 0 ≤ c / u := by positivity
    have : 0 ≤ 1 / u := by positivity
    nlinarith
  calc (1 + z * c) ^ k ≤ (D * (u * z + 1)) ^ k := pow_le_pow_left₀ (by positivity) hv _
    _ = D ^ k * (u * z + 1) ^ k := mul_pow _ _ _
    _ ≤ D ^ k * (Real.exp (u * z + 1) * k.factorial) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD0 _)
        exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) _)
    _ = _ := by rw [Real.exp_add]; ring

theorem poly_le {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B k j : ℕ) (M : ℝ), 1 ≤ B → 0 ≤ M → M ≤ A * (B : ℝ) ^ 4 * k → j ≤ 6 →
      (1 + M) ^ j ≤ C * (B : ℝ) ^ 24 * Real.exp (δ / 4 * k) := by
  obtain ⟨d, hd0, hd⟩ := exp_poly_bound (c := 1) zero_le_one (u := δ / 4) (by positivity) 6
  refine ⟨(A + 1) ^ 6 * d, by positivity, ?_⟩
  intro B k j M hB hM0 hM hj
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB4 : (1 : ℝ) ≤ (B : ℝ) ^ 4 := one_le_pow₀ hB1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : 1 + M ≤ (A + 1) * (B : ℝ) ^ 4 * (1 + k) := by
    have : 0 ≤ A * (B : ℝ) ^ 4 * k := by positivity
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hB4), mul_nonneg hk (sub_nonneg.mpr hB4)]
  have hk6 := hd k hk
  calc (1 + M) ^ j ≤ (1 + M) ^ 6 := pow_le_pow_right₀ (by linarith) hj
    _ ≤ ((A + 1) * (B : ℝ) ^ 4 * (1 + k)) ^ 6 := pow_le_pow_left₀ (by linarith) h1 _
    _ = (A + 1) ^ 6 * (B : ℝ) ^ 24 * (1 + k) ^ 6 := by ring
    _ ≤ (A + 1) ^ 6 * (B : ℝ) ^ 24 * (d * Real.exp (δ / 4 * k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using hk6
    _ = _ := by ring

theorem term_le {δ : ℝ} (hδ : 0 < δ) (A Kd : ℝ) (hA : 0 ≤ A) (hKd : 0 ≤ Kd) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c CB L : ℝ) (B k j : ℕ) (M sd bi : ℝ), 0 ≤ c → 1 ≤ L → 1 ≤ B →
      (B : ℝ) ≤ CB * L ^ 2 → c * (4 * CB + 3) ≤ δ / 4 → 0 ≤ M → M ≤ A * (B : ℝ) ^ 4 * k →
      sd ≤ ((k : ℝ) + 1) * (4 * B + 3) → 0 ≤ bi → j ≤ 6 →
      Kd * Real.exp (c * sd / L ^ 2) * (1 + M) ^ j * bi ≤
        C * (B : ℝ) ^ 24 * (Real.exp (-(δ * k / 2)) * (Real.exp (δ * k) * bi)) := by
  obtain ⟨C₂, hC₂, hC⟩ := poly_le hδ A hA
  refine ⟨Kd * C₂ * Real.exp (δ / 4), by positivity, ?_⟩
  intro c CB L B k j M sd bi hc hL hB hBCB hcCB hM0 hM hsd hbi hj
  have hL2 : 0 < L ^ 2 := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpoly := hC B k j M hB hM0 hM hj
  have hexp : Real.exp (c * sd / L ^ 2) ≤ Real.exp (δ / 4 * (k + 1)) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hL2]
    have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have h1 : sd ≤ ((k : ℝ) + 1) * ((4 * CB + 3) * L ^ 2) := by
      refine hsd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      nlinarith
    calc c * sd ≤ c * (((k : ℝ) + 1) * ((4 * CB + 3) * L ^ 2)) := mul_le_mul_of_nonneg_left h1 hc
      _ = (c * (4 * CB + 3)) * ((k + 1) * L ^ 2) := by ring
      _ ≤ (δ / 4) * ((k + 1) * L ^ 2) := mul_le_mul_of_nonneg_right hcCB (by positivity)
      _ = _ := by ring
  have hE : Real.exp (-(δ * k / 2)) * Real.exp (δ * k) = Real.exp (δ * k / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Kd * Real.exp (c * sd / L ^ 2) * (1 + M) ^ j * bi
      ≤ Kd * Real.exp (δ / 4 * (k + 1)) * (C₂ * (B : ℝ) ^ 24 * Real.exp (δ / 4 * k)) * bi := by
        gcongr
    _ = Kd * C₂ * Real.exp (δ / 4) * (B : ℝ) ^ 24 * (Real.exp (δ * k / 2) * bi) := by
        have : Real.exp (δ / 4 * (k + 1)) * Real.exp (δ / 4 * k) =
            Real.exp (δ / 4) * Real.exp (δ * k / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ = Kd * C₂ * (B : ℝ) ^ 24 * (Real.exp (δ / 4 * (k + 1)) * Real.exp (δ / 4 * k)) * bi := by ring
          _ = _ := by rw [this]; ring
    _ = _ := by
        rw [← hE]; ring

theorem decay_nat {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 / δ ≤ m) {B k s : ℕ} (hB : 1 ≤ B)
    (hs : s ≤ (k + 1) * (4 * B + 3)) : ((s / (8 * (B * m)) : ℕ) : ℝ) ≤ δ * k / 2 := by
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm1 : 0 < m := by exact_mod_cast hm0
  have h1 : s / (8 * B) ≤ k := by
    have : s < (k + 1) * (8 * B) := by nlinarith
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 8 * B)).mpr this
    omega
  have h2 : s / (8 * (B * m)) ≤ k / m := by
    rw [show 8 * (B * m) = 8 * B * m by ring, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right h1
  have h3 : ((k / m : ℕ) : ℝ) ≤ (k : ℝ) / m := Nat.cast_div_le
  have h4 : (1 : ℝ) / m ≤ δ / 2 := by
    rw [div_le_iff₀ hm0]
    rw [div_le_iff₀ hδ] at hm
    nlinarith
  calc ((s / (8 * (B * m)) : ℕ) : ℝ) ≤ ((k / m : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ (k : ℝ) / m := h3
    _ = k * (1 / m) := by ring
    _ ≤ k * (δ / 2) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = _ := by ring

open YM.Next.Rank.Thirst in
theorem sum_anchor {n : ℕ} {L : ℕ+} (A : Activities (G n) L) (p : BudgetPoint) (b : ℕ → ℝ)
    {allow : ℝ}
    (hbud : ∀ x : Lattice.Site L, SumBudget (fun i => if (A.reg i).site = x then
      p.mass (A.reg i).support (b i) else 0) allow)
    (e : Edge (Lattice.Site L)) {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hm : 0 < p.B * m) (f : ℕ → ENNReal)
    (hf : ∀ i, e ∈ enlarge (A.reg i).support → f i ≤
      ENNReal.ofReal (C * Real.exp (-((separation (A.reg i).site e.1 / (8 * (p.B * m)) : ℕ) : ℝ))) *
        ENNReal.ofReal (p.mass (A.reg i).support (b i))) :
    (∑' i, if e ∈ enlarge (A.reg i).support then f i else 0) ≤
      ENNReal.ofReal (C * allow * wilt (p.B * m)) := by
  classical
  have hallow : 0 ≤ allow :=
    (tsum_nonneg (hbud e.1).1).trans (hbud e.1).2.2
  set g : ℕ → ENNReal := fun i => if e ∈ enlarge (A.reg i).support then f i else 0 with hg
  set r : Lattice.Site L → ℝ := fun x =>
    ((separation x e.1 / (8 * (p.B * m)) : ℕ) : ℝ) with hr
  have hx : ∀ x : Lattice.Site L, (∑' i, if (A.reg i).site = x then g i else 0) ≤
      ENNReal.ofReal (C * Real.exp (-r x)) * ENNReal.ofReal allow := by
    intro x
    calc (∑' i, if (A.reg i).site = x then g i else 0)
        ≤ ∑' i, ENNReal.ofReal (C * Real.exp (-r x)) * ENNReal.ofReal
            (if (A.reg i).site = x then p.mass (A.reg i).support (b i) else 0) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          by_cases hi : (A.reg i).site = x
          · simp only [hi, if_true]
            by_cases he : e ∈ enlarge (A.reg i).support
            · simp only [hg, he, if_true]
              have := hf i he
              rw [← hi]
              exact this
            · simp [hg, he]
          · simp [hi]
      _ = ENNReal.ofReal (C * Real.exp (-r x)) * ∑' i, ENNReal.ofReal
            (if (A.reg i).site = x then p.mass (A.reg i).support (b i) else 0) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (C * Real.exp (-r x)) * ENNReal.ofReal allow := by
          apply mul_le_mul_right
          rw [← ENNReal.ofReal_tsum_of_nonneg (hbud x).1 (hbud x).2.1]
          exact ENNReal.ofReal_le_ofReal (hbud x).2.2
  calc (∑' i, g i) = ∑' i, ∑ x : Lattice.Site L, if (A.reg i).site = x then g i else 0 := by
        congr 1; funext i; simp
    _ = ∑ x : Lattice.Site L, ∑' i, if (A.reg i).site = x then g i else 0 :=
        Summable.tsum_finsetSum fun x _ => ENNReal.summable
    _ ≤ ∑ x : Lattice.Site L, ENNReal.ofReal (C * Real.exp (-r x)) * ENNReal.ofReal allow :=
        Finset.sum_le_sum fun x _ => hx x
    _ = ENNReal.ofReal (∑ x : Lattice.Site L, C * Real.exp (-r x) * allow) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc ∑ x : Lattice.Site L, C * Real.exp (-r x) * allow
            = C * allow * ∑ x : Lattice.Site L, Real.exp (-r x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
          _ ≤ C * allow * wilt (p.B * m) :=
              mul_le_mul_of_nonneg_left (range_wilt e.1 (p.B * m) hm) (by positivity)

/-! ### The sum over the supports -/

theorem weighted_sum_le (n : ℕ) (coordinates : T0c.Stmt) : ∃ Kd : ℝ, 0 ≤ Kd ∧ ∀ {L : ℕ+}
    {p : BudgetPoint} {A : Activities (G n) L}, (∀ i, p.Regular (A.reg i).support (A.E i)) →
    ∀ {b : ℕ → ℝ}, (∀ i, p.supBounds (A.reg i).site (A.reg i).support (A.E i) (b i)) →
    (∀ j, j ≤ 6 → Summable fun i => (1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * b i) →
    (∀ X : Finset (Link (Torus L)), IsCk 6 (ECore A p.threshold X) X) →
    ∀ (c ℓ : ℝ) (e : Link (Torus L)) (j : ℕ), j ≤ 6 →
      (∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X),
        ENNReal.ofReal (Real.exp (c * sdiam X / ℓ) * (p.threshold / 2) ^ j) *
          supDeriv (ECore A p.threshold X) X j) ≤
      ∑' i, if e ∈ enlarge (A.reg i).support then ENNReal.ofReal (Kd *
        Real.exp (c * (sdiam (enlarge (A.reg i).support) : ℝ) / ℓ) *
        ((1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * b i)) else 0 := by
  classical
  obtain ⟨Kd, hKd0, hKd⟩ := derivX_le n coordinates
  refine ⟨Kd, hKd0, ?_⟩
  intro L p A hreg b hb hsum hX c ℓ e j hj
  set u : ℕ → ENNReal := fun i => ENNReal.ofReal (Kd *
        Real.exp (c * (sdiam (enlarge (A.reg i).support) : ℝ) / ℓ) *
        ((1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * b i)) with hu
  have hb0 : ∀ i, 0 ≤ b i := fun i => (hb i).1
  have hs0 : ∀ i, 0 ≤ (1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * b i :=
    fun i => mul_nonneg (by positivity) (hb0 i)
  have step : ∀ X : Finset (Link (Torus L)),
      ENNReal.ofReal (Real.exp (c * sdiam X / ℓ) * (p.threshold / 2) ^ j) *
        supDeriv (ECore A p.threshold X) X j ≤
      ∑' i : {i : ℕ // enlarge (A.reg i).support = X}, u i.1 := by
    intro X
    have hsumX : Summable fun i : {i : ℕ // enlarge (A.reg i).support = X} =>
        (1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ j * b i.1 := (hsum j hj).subtype _
    unfold supDeriv
    rw [ENNReal.mul_iSup]
    refine iSup_le fun U => ?_
    have h1 := hKd hreg hb hsum X (hX X) U j hj
    have hW : 0 ≤ Real.exp (c * sdiam X / ℓ) := (Real.exp_pos _).le
    have hnn : ((‖derivX (ECore A p.threshold X) X U j‖₊ : NNReal) : ENNReal) =
        ENNReal.ofReal ‖derivX (ECore A p.threshold X) X U j‖ := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    have ht := p.threshold_pos
    rw [hnn, ← ENNReal.ofReal_mul (mul_nonneg hW (pow_nonneg (by linarith) _))]
    have h2 : Real.exp (c * sdiam X / ℓ) * (p.threshold / 2) ^ j *
        ‖derivX (ECore A p.threshold X) X U j‖ ≤ ∑' i : {i : ℕ // enlarge (A.reg i).support = X},
          Kd * Real.exp (c * (sdiam (enlarge (A.reg i.1).support) : ℝ) / ℓ) *
            ((1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ j * b i.1) := by
      have : ∀ i : {i : ℕ // enlarge (A.reg i).support = X},
          Kd * Real.exp (c * (sdiam (enlarge (A.reg i.1).support) : ℝ) / ℓ) *
            ((1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ j * b i.1) =
          Real.exp (c * sdiam X / ℓ) * Kd *
            ((1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ j * b i.1) := by
        intro i; rw [i.2]; ring
      simp_rw [this]
      rw [tsum_mul_left]
      calc _ = Real.exp (c * sdiam X / ℓ) * ((p.threshold / 2) ^ j *
            ‖derivX (ECore A p.threshold X) X U j‖) := by ring
        _ ≤ Real.exp (c * sdiam X / ℓ) * (Kd * ∑' i : {i : ℕ // enlarge (A.reg i).support = X},
            (1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ j * b i.1) :=
            mul_le_mul_of_nonneg_left h1 hW
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    have hsX : Summable fun i : {i : ℕ // enlarge (A.reg i).support = X} =>
        Kd * Real.exp (c * (sdiam (enlarge (A.reg i.1).support) : ℝ) / ℓ) *
          ((1 + ((faceSet (A.reg i.1).support).card : ℝ)) ^ j * b i.1) :=
      (hsumX.mul_left (Real.exp (c * sdiam X / ℓ) * Kd)).congr fun i => by rw [i.2]; ring
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (mul_nonneg hKd0 (Real.exp_pos _).le) (hs0 _)) hsX]
  have hfib : ∀ X : Finset (Link (Torus L)),
      (if e ∈ X then ∑' i : {i : ℕ // enlarge (A.reg i).support = X}, u i.1 else 0) =
      ∑' i : ((fun i => enlarge (A.reg i).support) ⁻¹' {X}),
        (if e ∈ enlarge (A.reg i.1).support then u i.1 else 0) := by
    intro X
    by_cases hX' : e ∈ X
    · rw [if_pos hX']
      refine tsum_congr fun i => ?_
      have hi : enlarge (A.reg i.1).support = X := i.2
      rw [if_pos (by rw [hi]; exact hX')]
    · rw [if_neg hX']
      symm
      refine (tsum_congr fun i => if_neg ?_).trans tsum_zero
      have hi : enlarge (A.reg i.1).support = X := i.2
      rwa [hi]
  calc _ ≤ ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X),
        ∑' i : {i : ℕ // enlarge (A.reg i).support = X}, u i.1 := Finset.sum_le_sum fun X _ => step X
    _ = ∑ X : Finset (Link (Torus L)), if e ∈ X then
        ∑' i : {i : ℕ // enlarge (A.reg i).support = X}, u i.1 else 0 := by
        rw [Finset.sum_filter]
    _ = ∑ X : Finset (Link (Torus L)), ∑' i : ((fun i => enlarge (A.reg i).support) ⁻¹' {X}),
        (if e ∈ enlarge (A.reg i.1).support then u i.1 else 0) := Finset.sum_congr rfl fun X _ => hfib X
    _ = ∑' X : Finset (Link (Torus L)), ∑' i : ((fun i => enlarge (A.reg i).support) ⁻¹' {X}),
        (if e ∈ enlarge (A.reg i.1).support then u i.1 else 0) := (tsum_fintype _).symm
    _ = _ := ENNReal.tsum_fiberwise (fun i => if e ∈ enlarge (A.reg i).support then u i else 0)
        (fun i => enlarge (A.reg i).support)

theorem faceCard_le {L : ℕ+} (B : ℕ) (hB : 1 ≤ B) (S : Support L) :
    ((faceSet S).card : ℝ) ≤ (4 * (Fintype.card PlaqAxes : ℝ) * 81) * (B : ℝ) ^ 4 *
      (coverNumber B S : ℝ) := by
  have h1 : (faceSet S).card ≤ 4 * Fintype.card PlaqAxes * S.card := faceSet_card_le S
  have h2 : S.card ≤ coverNumber B S * (B + B + 1) ^ 4 := Corona.pays S B
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h3 : (S.card : ℝ) ≤ (coverNumber B S : ℝ) * (81 * (B : ℝ) ^ 4) := by
    calc (S.card : ℝ) ≤ ((coverNumber B S * (B + B + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (coverNumber B S : ℝ) * (2 * B + 1) ^ 4 := by push_cast; ring
      _ ≤ (coverNumber B S : ℝ) * (81 * (B : ℝ) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have : (2 * (B : ℝ) + 1) ^ 4 ≤ (3 * B) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
          calc _ ≤ _ := this
            _ = _ := by ring
  calc ((faceSet S).card : ℝ) ≤ ((4 * Fintype.card PlaqAxes * S.card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = 4 * (Fintype.card PlaqAxes : ℝ) * (S.card : ℝ) := by push_cast; ring
    _ ≤ 4 * (Fintype.card PlaqAxes : ℝ) * ((coverNumber B S : ℝ) * (81 * (B : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem summable_mass {n : ℕ} {L : ℕ+} {A : Activities (G n) L} {p : BudgetPoint} {b : ℕ → ℝ}
    {allow : ℝ} (hbud : ∀ x : Lattice.Site L, SumBudget (fun i => if (A.reg i).site = x then
      p.mass (A.reg i).support (b i) else 0) allow) :
    Summable fun i => p.mass (A.reg i).support (b i) := by
  classical
  have h : (fun i => p.mass (A.reg i).support (b i)) = fun i => ∑ x : Lattice.Site L,
      if (A.reg i).site = x then p.mass (A.reg i).support (b i) else 0 := by
    funext i; simp
  rw [h]
  exact summable_sum fun x _ => (hbud x).2.1

theorem summable_poly {n : ℕ} {L : ℕ+} {A : Activities (G n) L} {p : BudgetPoint} {b : ℕ → ℝ}
    {allow : ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hbud : ∀ x : Lattice.Site L, SumBudget (fun i => if (A.reg i).site = x then
      p.mass (A.reg i).support (b i) else 0) allow)
    (hB : 1 ≤ p.B) (j : ℕ) (hj : j ≤ 6) :
    Summable fun i => (1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * b i := by
  have hδ := p.exponent_pos
  obtain ⟨C, hC0, hC⟩ := poly_le hδ (4 * (Fintype.card PlaqAxes : ℝ) * 81) (by positivity)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (hb0 i)) (fun i => ?_)
    ((summable_mass hbud).mul_left (C * (p.B : ℝ) ^ 24))
  have hM := faceCard_le p.B hB (A.reg i).support
  have h1 := hC p.B (coverNumber p.B (A.reg i).support) j _ hB (Nat.cast_nonneg _) hM hj
  have h2 : Real.exp (p.supportExponent / 4 * (coverNumber p.B (A.reg i).support : ℝ)) ≤
      Real.exp (p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ) := by positivity
    nlinarith
  unfold BudgetPoint.mass
  calc (1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * b i
      ≤ (C * (p.B : ℝ) ^ 24 * Real.exp (p.supportExponent / 4 * (coverNumber p.B (A.reg i).support : ℝ))) *
          b i := mul_le_mul_of_nonneg_right h1 (hb0 i)
    _ ≤ (C * (p.B : ℝ) ^ 24 * Real.exp (p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ))) *
          b i := by gcongr; exact hb0 i
    _ = _ := by ring

open YM.Next.Rank.Thirst in
theorem main_bound (n : ℕ) (coordinates : T0c.Stmt) {δ : ℝ} (hδ : 0 < δ) {CB : ℝ}
    {m : ℕ} (hm : 2 / δ ≤ m) (hm1 : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℕ+} {p : BudgetPoint} {A : Activities (G n) L} {allow : ℝ},
      p.supportExponent = δ → (∀ i, p.Regular (A.reg i).support (A.E i)) →
      (∀ X : Finset (Link (Torus L)), IsCk 6 (ECore A p.threshold X) X) → A.EBound p allow →
      ∀ {c α : ℝ}, 0 ≤ c → c * (4 * CB + 3) ≤ δ / 4 → 1 ≤ Real.log α →
      (p.B : ℝ) ≤ CB * Real.log α ^ 2 → ∀ (e : Link (Torus L)) (j : ℕ), j ≤ 6 →
      (∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => e ∈ X),
        ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * (p.threshold / 2) ^ j) *
          supDeriv (ECore A p.threshold X) X j) ≤ ENNReal.ofReal (K * (p.B : ℝ) ^ 28 * allow) := by
  classical
  obtain ⟨Kd, hKd0, hKd⟩ := weighted_sum_le n coordinates
  obtain ⟨C₁, hC₁0, hC₁⟩ := term_le hδ (4 * (Fintype.card PlaqAxes : ℝ) * 81) Kd (by positivity) hKd0
  have hW0 : 0 ≤ ∑' i, welter i := tsum_nonneg fun i => by unfold welter; positivity
  refine ⟨C₁ * (33 ^ 4 * (m : ℝ) ^ 4 * ∑' i, welter i), by positivity, ?_⟩
  intro L p A allow hδp hreg hX hEB c α hc hcCB hL hBCB e j hj
  subst hδp
  obtain ⟨b, hb, hbud⟩ := hEB
  have hb0 : ∀ i, 0 ≤ b i := fun i => (hb i).1
  have hB1 : 1 ≤ p.B := p.B_pos
  have hB1' : (1 : ℝ) ≤ p.B := by exact_mod_cast hB1
  have hsum := summable_poly hb0 hbud hB1
  refine (hKd hreg hb hsum hX c (Real.log α ^ 2) e j hj).trans ?_
  have hmB : 0 < p.B * m := Nat.mul_pos p.B_pos hm1
  refine (sum_anchor A p b hbud e (C := C₁ * (p.B : ℝ) ^ 24) (by positivity) hmB _ ?_).trans ?_
  · intro i hmem
    have hdist := cover_distance p.B (A.reg i).support (A.reg i).site (A.reg i).anchor e hmem
    rw [separation_comm] at hdist
    have hsd : ((sdiam (enlarge (A.reg i).support) : ℕ) : ℝ) ≤
        ((coverNumber p.B (A.reg i).support : ℝ) + 1) * (4 * p.B + 3) := by
      have := enlarge_diameter_le p.B (A.reg i).support
      exact_mod_cast this
    have hM := faceCard_le p.B hB1 (A.reg i).support
    have key := hC₁ c CB (Real.log α) p.B (coverNumber p.B (A.reg i).support) j _
      ((sdiam (enlarge (A.reg i).support) : ℕ) : ℝ) (b i) hc hL hB1 hBCB hcCB (Nat.cast_nonneg _)
      hM hsd (hb0 i) hj
    have hr := decay_nat hδ hm hB1 hdist
    have hexp : Real.exp (-(p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ) / 2)) ≤
        Real.exp (-((separation (A.reg i).site e.1 / (8 * (p.B * m)) : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold BudgetPoint.mass
    calc _ = Kd * Real.exp (c * ((sdiam (enlarge (A.reg i).support) : ℕ) : ℝ) / Real.log α ^ 2) *
          (1 + ((faceSet (A.reg i).support).card : ℝ)) ^ j * b i := by ring
      _ ≤ _ := key
      _ ≤ _ := by
        have h0 : 0 ≤ Real.exp (p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ)) * b i :=
          mul_nonneg (Real.exp_pos _).le (hb0 i)
        have : 0 ≤ C₁ * (p.B : ℝ) ^ 24 := by positivity
        calc C₁ * (p.B : ℝ) ^ 24 * (Real.exp (-(p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ) / 2)) *
              (Real.exp (p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ)) * b i))
            = (C₁ * (p.B : ℝ) ^ 24) * (Real.exp (-(p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ) / 2)) *
              (Real.exp (p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ)) * b i)) := rfl
          _ ≤ (C₁ * (p.B : ℝ) ^ 24) * (Real.exp (-((separation (A.reg i).site e.1 / (8 * (p.B * m)) : ℕ) : ℝ)) *
              (Real.exp (p.supportExponent * (coverNumber p.B (A.reg i).support : ℝ)) * b i)) := by
              gcongr
          _ = _ := by ring
  · apply ENNReal.ofReal_le_ofReal
    unfold wilt
    push_cast
    apply le_of_eq
    ring

/-! ### The polylogarithmic loss -/

theorem exp_one_lt_four : Real.exp 1 < 4 := by
  have h2 : Real.exp (1 / 2) < 1 / (1 - 1 / 2) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have h3 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h4 := Real.exp_pos (1 / 2)
  nlinarith

theorem final_asymp (K : ℝ) : ∃ h₀ : ℝ, 12 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
    K * ((⌈(Real.log h) ^ 2⌉₊ : ℕ) : ℝ) ^ 28 * ((Real.sqrt h)⁻¹) ^ ((11 : ℝ) / 5) ≤
      (3 * h) ^ (-(21 / 20 : ℝ)) := by
  set K' : ℝ := |K| * 2 ^ 28 + 1 with hK'
  have hK'pos : 0 < K' := by positivity
  set c0 : ℝ := (3 : ℝ) ^ (-(21 / 20 : ℝ)) / K' with hc0
  have hc0pos : 0 < c0 := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (56 : ℝ) (show (0 : ℝ) < 1 / 20 by norm_num)).def hc0pos
  obtain ⟨h₀, hh₀⟩ := Filter.eventually_atTop.mp (hlo.and (Filter.eventually_ge_atTop (12 : ℝ)))
  refine ⟨max h₀ 12, le_max_right _ _, fun h hh => ?_⟩
  obtain ⟨hlo', h12⟩ := hh₀ h ((le_max_left _ _).trans hh)
  have hh12 : 12 ≤ h := (le_max_right _ _).trans hh
  have hpos : 0 < h := by linarith
  have hlog1 : 1 ≤ Real.log h := by
    have : Real.exp 1 ≤ h := by
      have := exp_one_lt_four
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hlog0 : 0 ≤ Real.log h := by linarith
  have hB : ((⌈(Real.log h) ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * Real.log h ^ 2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg (Real.log h))
    nlinarith
  have hB0 : (0 : ℝ) ≤ ((⌈(Real.log h) ^ 2⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : ((Real.sqrt h)⁻¹) ^ ((11 : ℝ) / 5) = h ^ (-(11 / 10 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_mul hpos.le]
    norm_num
  have hsplit : h ^ (-(11 / 10 : ℝ)) = h ^ (-(21 / 20 : ℝ)) * h ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add hpos]; norm_num
  have hlog56 : Real.log h ^ (56 : ℝ) = Real.log h ^ 56 := by
    rw [← Real.rpow_natCast]; norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _), Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    hlog56] at hlo'
  have hpow : (⌈(Real.log h) ^ 2⌉₊ : ℝ) ^ 28 ≤ 2 ^ 28 * Real.log h ^ 56 := by
    calc _ ≤ (2 * Real.log h ^ 2) ^ 28 := pow_le_pow_left₀ hB0 hB 28
      _ = _ := by ring
  have hh20 : 0 < h ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hpos _
  have hneg : h ^ (-(1 / 20 : ℝ)) = (h ^ (1 / 20 : ℝ))⁻¹ := Real.rpow_neg hpos.le _
  rw [hsq, hsplit, Real.mul_rpow (by norm_num) hpos.le]
  have hmain : K * (⌈(Real.log h) ^ 2⌉₊ : ℝ) ^ 28 * h ^ (-(1 / 20 : ℝ)) ≤ (3 : ℝ) ^ (-(21 / 20 : ℝ)) := by
    rw [hneg]
    rw [← div_eq_mul_inv, div_le_iff₀ hh20]
    have h1 : K * (⌈(Real.log h) ^ 2⌉₊ : ℝ) ^ 28 ≤ |K| * (2 ^ 28 * Real.log h ^ 56) :=
      calc _ ≤ |K| * (⌈(Real.log h) ^ 2⌉₊ : ℝ) ^ 28 :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (abs_nonneg K)
    calc K * (⌈(Real.log h) ^ 2⌉₊ : ℝ) ^ 28 ≤ |K| * (2 ^ 28 * Real.log h ^ 56) := h1
      _ ≤ (|K| * 2 ^ 28 + 1) * Real.log h ^ 56 := by nlinarith [pow_nonneg hlog0 56]
      _ ≤ K' * (c0 * h ^ (1 / 20 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hlo' hK'pos.le
      _ = _ := by rw [hc0]; field_simp
  calc K * (⌈(Real.log h) ^ 2⌉₊ : ℝ) ^ 28 * (h ^ (-(21 / 20 : ℝ)) * h ^ (-(1 / 20 : ℝ)))
      = (K * (⌈(Real.log h) ^ 2⌉₊ : ℝ) ^ 28 * h ^ (-(1 / 20 : ℝ))) * h ^ (-(21 / 20 : ℝ)) := by ring
    _ ≤ (3 : ℝ) ^ (-(21 / 20 : ℝ)) * h ^ (-(21 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hpos.le _)

theorem bar_le_hat {n : ℕ} {p : Sheet (G n)} {b : YM.Lattice.Side} {F : HS.PrefixFamily p b}
    {nn v i : ℕ} {u : Rep (G n) ((F.levels nn).S.side i v)}
    {w : Rep (G n) ((F.levels nn).S.side (i + 1) v)} (hu : Coarse F nn v i u w) :
    F.bar ≤ (F.levels nn).clock.hatBeta i := by
  have hb : 0 < Real.log b.val := by
    rw [← F.block nn i hu.lt]
    exact HS.step_pos (F.levels nn) i
  have dpos : 0 < (G n).slopeConstant * Real.log b.val :=
    mul_pos (Gauge.slopeConstant_pos (HS.SU.simple n)) hb
  have hh : (F.levels nn).clock.hatBeta i = F.bar + i * ((G n).slopeConstant * Real.log b.val) :=
    F.hat nn i (Nat.le_of_lt hu.lt)
  rw [hh]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) dpos.le)

theorem proof (n : ℕ) (h0c : T0c.Stmt) (_h100 : T10_0.Stmt) (h101 : T10_1.Stmt)
    (h103a : T10_3a.Stmt n) : T10_3b.Stmt n := by
  classical
  intro p hfirst b
  have hδ : 0 < (p.profile p.first).supportExponent := (p.profile p.first).price_pos
  set δ := (p.profile p.first).supportExponent with hδdef
  obtain ⟨cτ, Cτ, cB, CB, hcτ, hcB, hscale⟩ := h101.2
  obtain ⟨h₁, h₁12, hloop⟩ := hscale 1 zero_lt_one
  obtain ⟨h₃a, h3a⟩ := h103a p hfirst b
  set CB' : ℝ := max CB 0 with hCB'
  have hCB'0 : 0 ≤ CB' := le_max_right _ _
  set m : ℕ := ⌈2 / δ⌉₊ + 1 with hmdef
  have hm : 2 / δ ≤ m := by
    have := Nat.le_ceil (2 / δ)
    rw [hmdef]; push_cast; linarith
  have hm1 : 1 ≤ m := by omega
  obtain ⟨K, hK0, hK⟩ := main_bound n h0c hδ (CB := CB') hm hm1
  obtain ⟨h₀, h₀12, hasymp⟩ := final_asymp K
  have hd4 : 0 < 4 * (4 * CB' + 3) := by positivity
  refine ⟨min (1 / 20) (δ / (4 * (4 * CB' + 3))), max (max (max h₁ h₃a) 16)
    (max (3 * ((G n).slopeConstant * Real.log b.val)) h₀), lt_min (by norm_num) (by positivity), ?_⟩
  intro c hc hc3 F hF nn v i u w hu L E e j hj
  have hc20 : c ≤ 1 / 20 := hc3.trans (min_le_left _ _)
  have hcδ : c * (4 * CB' + 3) ≤ δ / 4 := by
    have h1 : c ≤ δ / (4 * (4 * CB' + 3)) := hc3.trans (min_le_right _ _)
    rw [le_div_iff₀ hd4] at h1
    nlinarith
  have hFa : max (max h₁ h₃a) 16 ≤ F.bar := (le_max_left _ _).trans hF
  have hFb : max (3 * ((G n).slopeConstant * Real.log b.val)) h₀ ≤ F.bar := (le_max_right _ _).trans hF
  have hFh₁ : h₁ ≤ F.bar := (le_max_left _ _).trans ((le_max_left _ _).trans hFa)
  have hF3 : h₃a ≤ F.bar := (le_max_right _ _).trans ((le_max_left _ _).trans hFa)
  have hF16 : 16 ≤ F.bar := (le_max_right _ _).trans hFa
  have hFd : 3 * ((G n).slopeConstant * Real.log b.val) ≤ F.bar := (le_max_left _ _).trans hFb
  have hFh₀ : h₀ ≤ F.bar := (le_max_right _ _).trans hFb
  have hbar := bar_le_hat hu
  have hhat₁ : h₁ ≤ (F.levels nn).clock.hatBeta i := hFh₁.trans hbar
  have hhat16 : 16 ≤ (F.levels nn).clock.hatBeta i := hF16.trans hbar
  have hscl := coefficient_scale h101 hu (by linarith) (hFd.trans hbar)
  have hcov := (hloop (F.levels nn) i u.beta hhat₁ hscl.1 hscl.2).2.1.2
  have hα4 : 4 ≤ u.beta := by linarith [hscl.1]
  have hlog1 : 1 ≤ Real.log u.beta := by
    have := exp_one_lt_four
    simpa using Real.log_le_log (Real.exp_pos 1) (this.le.trans hα4)
  have hpoint : u.p = (F.levels nn).budget i := hu.lives.point
  have hBeq : u.p.B = (F.levels nn).clock.coverSize i := by rw [hpoint]; rfl
  have hδp : u.p.supportExponent = δ := by
    rw [hpoint]
    change ((F.levels nn).params i).supportExponent = _
    rw [F.params nn i (Nat.le_of_lt hu.lt)]
  have hBCB : (u.p.B : ℝ) ≤ CB' * Real.log u.beta ^ 2 := by
    rw [hBeq]
    exact hcov.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have h3 := h3a F hF3 nn v i u w hu
  obtain ⟨_, _, _, hX, _⟩ := h3
  have hlab := hu.lives.valid.labels
  have main := hK (L := (F.levels nn).S.side i v) hδp hlab.regular.smooth hX hlab.boundE hc.le hcδ hlog1
    hBCB e j hj
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 < (F.levels nn).clock.hatBeta i := by linarith
  have h1 := hasymp ((F.levels nn).clock.hatBeta i) (hFh₀.trans hbar)
  rw [hBeq]
  have h2 : K * ((F.levels nn).clock.coverSize i : ℝ) ^ 28 * ((F.levels nn).clock.allowance i) ≤
      (3 * (F.levels nn).clock.hatBeta i) ^ (-(21 / 20 : ℝ)) := h1
  refine h2.trans ?_
  have hα0 : 0 < u.beta := by linarith
  calc (3 * (F.levels nn).clock.hatBeta i) ^ (-(21 / 20 : ℝ))
      ≤ (3 * (F.levels nn).clock.hatBeta i) ^ (-1 - c) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ u.beta ^ (-1 - c) :=
        Real.rpow_le_rpow_of_nonpos hα0 hscl.2 (by linarith)

end Bridge.T10_3b
