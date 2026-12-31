module

public import Phi44Eps.Proofs.S7.Norms.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The jumps are moved to the test function

Paper `paper/phi44eps.tex`, lines 2135–2138. If the point `z_i` is displaced by an independent vector with the weights `q`, then the integral of `f` is the integral of the mean `f^{(i)}` of `f` over the
displacements, `jumpTest`. The configurations are represented with the first point at the origin, so after the displacement of a point the family is translated back (`slide`).
-/

@[expose] public section

open Finset

namespace Phi44Eps.Proofs.NormFlow

variable {m : ℕ} [NeZero m] {R : ℝ} {q : Site → ℝ} {w : (Fin m → Site) → ℝ} {f : (Fin m → Space) → ℝ}

/-- The weights are functions of configurations modulo translations. -/
def Invariant (w : (Fin m → Site) → ℝ) : Prop := ∀ (x : Fin m → Site) (c : Site), w (fun i => x i + c) = w x

/-- The translate of a family with the first point at the origin. -/
def pin (x : Fin m → Site) : PinnedFamily Site m := ⟨fun i => x i - x 0, fun i hi => by
  rw [show i = 0 from Fin.ext hi]
  exact sub_self _⟩

private theorem pinned_zero (x : PinnedFamily Site m) : x.1 0 = 0 := x.2 0 rfl

/-- The family `x` with the point `b` in place of `x_i`, and the displacement `x_i - b`. -/
def slide (i : Fin m) : (PinnedFamily Site m × Site) ≃ (PinnedFamily Site m × Site) where
  toFun p := (pin (Function.update p.1.1 i p.2), p.1.1 i - p.2)
  invFun p := (pin (Function.update p.1.1 i (p.1.1 i + p.2)), p.1.1 i - Function.update p.1.1 i (p.1.1 i + p.2) 0)
  left_inv p := by
    obtain ⟨x, b⟩ := p
    have h0 := pinned_zero x
    set c := Function.update x.1 i b 0 with hc
    have hu : Function.update (fun j => Function.update x.1 i b j - c) i (Function.update x.1 i b i - c + (x.1 i - b)) = fun j => x.1 j - c := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        abel
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) ?_
    · change Function.update (fun j => Function.update x.1 i b j - c) i (Function.update x.1 i b i - c + (x.1 i - b)) j -
        Function.update (fun j => Function.update x.1 i b j - c) i (Function.update x.1 i b i - c + (x.1 i - b)) 0 = x.1 j
      rw [hu]
      simp only [h0]
      abel
    · change Function.update x.1 i b i - c - Function.update (fun j => Function.update x.1 i b j - c) i (Function.update x.1 i b i - c + (x.1 i - b)) 0 = b
      rw [hu, Function.update_self]
      simp only [h0]
      abel
  right_inv p := by
    obtain ⟨y, v⟩ := p
    have h0 := pinned_zero y
    set c := Function.update y.1 i (y.1 i + v) 0 with hc
    have hu : Function.update (fun j => Function.update y.1 i (y.1 i + v) j - c) i (y.1 i - c) = fun j => y.1 j - c := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) ?_
    · change Function.update (fun j => Function.update y.1 i (y.1 i + v) j - c) i (y.1 i - c) j -
        Function.update (fun j => Function.update y.1 i (y.1 i + v) j - c) i (y.1 i - c) 0 = y.1 j
      rw [hu]
      simp only [h0]
      abel
    · change Function.update y.1 i (y.1 i + v) i - c - (y.1 i - c) = v
      rw [Function.update_self]
      abel

/-- The summand of a jump at the image of the pair `(y,v)`. -/
private theorem slide_symm_term (hw : Invariant w) (i : Fin m) (p : PinnedFamily Site m × Site) :
    q (((slide i).symm p).1.1 i - ((slide i).symm p).2) * w (Function.update ((slide i).symm p).1.1 i ((slide i).symm p).2) = q p.2 * w p.1.1 := by
  have h := (slide i).apply_symm_apply p
  set s := (slide i).symm p
  have h1 : pin (Function.update s.1.1 i s.2) = p.1 := congrArg Prod.fst h
  have h2 : s.1.1 i - s.2 = p.2 := congrArg Prod.snd h
  rw [h2, ← h1]
  congr 1
  have h3 := hw (Function.update s.1.1 i s.2) (-Function.update s.1.1 i s.2 0)
  simp only [← sub_eq_add_neg] at h3
  exact h3.symm

private theorem siteNorm_add (x y : Site) : siteNorm (x + y) ≤ siteNorm x + siteNorm y := by
  have h : siteToSpace (x + y) = siteToSpace x + siteToSpace y := by ext k; simp [siteToSpace]
  rw [siteNorm, h]
  exact norm_add_le _ _

private theorem siteNorm_sub (x y : Site) : siteNorm (x - y) ≤ siteNorm x + siteNorm y := by
  have h : siteToSpace (x - y) = siteToSpace x - siteToSpace y := by ext k; simp [siteToSpace]
  rw [siteNorm, h]
  exact norm_sub_le _ _

private theorem size_slide (i : Fin m) (p : PinnedFamily Site m × Site) :
    size ((slide i).symm p).1.1 ≤ 2 * (size p.1.1 * (1 + siteNorm p.2)) := by
  have hv : 0 ≤ siteNorm p.2 := norm_nonneg _
  have hy := familyNorm_nonneg p.1.1
  have h1 (j : Fin m) : siteNorm (Function.update p.1.1 i (p.1.1 i + p.2) j) ≤ familyNorm p.1.1 + siteNorm p.2 := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact (siteNorm_add _ _).trans (add_le_add_left (siteNorm_le_familyNorm _ _) _)
    · rw [Function.update_of_ne hj]
      exact (siteNorm_le_familyNorm _ _).trans (le_add_of_nonneg_right hv)
  have h2 : familyNorm ((slide i).symm p).1.1 ≤ 2 * (familyNorm p.1.1 + siteNorm p.2) := by
    refine ciSup_le fun j => (siteNorm_sub _ _).trans ?_
    linarith [h1 j, h1 0]
  unfold size
  nlinarith only [h2, hv, hy, mul_nonneg hy hv]

/-- The first moment of the displacements. -/
def StepMoment (q : Site → ℝ) : Prop := Summable fun v => |q v| * (1 + siteNorm v)

private theorem jump_summable (hq : StepMoment q) (hw : HasMoment w) (hi : Invariant w) (i : Fin m) :
    Summable fun p : PinnedFamily Site m × Site => |q (p.1.1 i - p.2) * w (Function.update p.1.1 i p.2)| * size p.1.1 := by
  rw [← (slide i).symm.summable_iff]
  have h : Summable fun p : PinnedFamily Site m × Site => 2 * ((|w p.1.1| * size p.1.1) * (|q p.2| * (1 + siteNorm p.2))) :=
    (Summable.mul_of_nonneg hw hq (fun x => mul_nonneg (abs_nonneg _) (size_pos x.1).le)
      fun v => mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (norm_nonneg _))).mul_left 2
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (abs_nonneg _) (size_pos _).le) (fun p => ?_) h
  rw [Function.comp_apply, slide_symm_term hi, abs_mul]
  calc |q p.2| * |w p.1.1| * size ((slide i).symm p).1.1 ≤ |q p.2| * |w p.1.1| * (2 * (size p.1.1 * (1 + siteNorm p.2))) :=
        mul_le_mul_of_nonneg_left (size_slide i p) (by positivity)
    _ = _ := by ring

/-- A jump preserves the finite first moment. -/
theorem HasMoment.jump (hw : HasMoment w) (hq : StepMoment q) (hi : Invariant w) (i : Fin m) : HasMoment (jumpShape q i w) := by
  have h := jump_summable hq hw hi i
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (size_pos x.1).le) (fun x => ?_) h.prod
  have h1 := h.prod_factor x
  have h2 : Summable fun b => |q (x.1 i - b) * w (Function.update x.1 i b)| :=
    (h1.mul_right (size x.1)⁻¹).congr fun b => mul_inv_cancel_right₀ (size_pos x.1).ne' _
  change _ ≤ ∑' b, |q (x.1 i - b) * w (Function.update x.1 i b)| * size x.1
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (tsum_of_norm_bounded h2.hasSum fun b => (Real.norm_eq_abs _).le) (size_pos x.1).le

/-- The mean of the test function over the displacements of the point `z_i` (line 2135). -/
noncomputable def jumpTest (q : Site → ℝ) (R : ℝ) (i : Fin m) (f : (Fin m → Space) → ℝ) (z : Fin m → Space) : ℝ :=
  ∑' v : Site, q v * f (Function.update z i (z i + scaledSite R v))

private theorem scaledSite_add (R : ℝ) (x y : Site) : scaledSite R (x + y) = scaledSite R x + scaledSite R y := by
  ext i
  simp [scaledSite, siteToSpace, mul_add]

/-- The jumps are moved to the test function. -/
theorem shapeIntegral_jump (hR : 0 < R) (hq : StepMoment q) (hw : HasMoment w) (hi : Invariant w) (hf : Growth f)
    (hinv : ∀ (z : Fin m → Space) (c : Space), f (fun i => z i + c) = f z) (i : Fin m) :
    shapeIntegral R (jumpShape q i w) f = shapeIntegral R w (jumpTest q R i f) := by
  let F (p : PinnedFamily Site m × Site) : ℝ := q (p.1.1 i - p.2) * w (Function.update p.1.1 i p.2) * f fun j => scaledSite R (p.1.1 j)
  let G (p : PinnedFamily Site m × Site) : ℝ := q p.2 * w p.1.1 * f (Function.update (fun j => scaledSite R (p.1.1 j)) i (scaledSite R (p.1.1 i) + scaledSite R p.2))
  have hF : Summable F := by
    refine Summable.of_norm_bounded ((jump_summable hq hw hi i).mul_left (growthConst m R)) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |q (p.1.1 i - p.2) * w (Function.update p.1.1 i p.2)| * (growthConst m R * size p.1.1) :=
          mul_le_mul_of_nonneg_left ((hf _).trans (growth_scaled hR p.1.1)) (abs_nonneg _)
      _ = _ := by ring
  have hFG (p : PinnedFamily Site m × Site) : F ((slide i).symm p) = G p := by
    change q _ * w _ * f _ = _
    rw [slide_symm_term hi]
    congr 1
    set c := Function.update p.1.1 i (p.1.1 i + p.2) 0
    have h := hinv (fun j => scaledSite R (((slide i).symm p).1.1 j)) (scaledSite R c)
    rw [← h]
    congr 1
    funext j
    rw [← scaledSite_add]
    change scaledSite R (Function.update p.1.1 i (p.1.1 i + p.2) j - c + c) = _
    rw [sub_add_cancel]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, scaledSite_add]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hG : Summable G := ((slide i).symm.summable_iff.2 hF).congr hFG
  have h1 : shapeIntegral R (jumpShape q i w) f = ∑' p, F p := by
    rw [hF.tsum_prod]
    exact tsum_congr fun x => tsum_mul_right.symm
  have h2 : shapeIntegral R w (jumpTest q R i f) = ∑' p, G p := by
    rw [hG.tsum_prod]
    refine tsum_congr fun x => ?_
    rw [jumpTest, ← tsum_mul_left]
    exact tsum_congr fun v => by ring
  rw [h1, h2, ← (slide i).symm.tsum_eq]
  exact tsum_congr hFG

omit [NeZero m] in
/-- The mean of a function of linear growth converges. -/
theorem summable_jumpTest (hR : 0 < R) (hq : StepMoment q) (hf : Growth f) (i : Fin m) (z : Fin m → Space) :
    Summable fun v => q v * f (Function.update z i (z i + scaledSite R v)) := by
  set A : ℝ := 1 + ∑ j, ‖z j‖ with hA
  have hA0 : 0 ≤ A := by positivity
  refine Summable.of_norm_bounded (Summable.mul_left (A + R⁻¹) hq) fun v => ?_
  have hn : ‖scaledSite R v‖ = R⁻¹ * siteNorm v := by rw [scaledSite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), siteNorm]
  have hs : ∑ j, ‖Function.update z i (z i + scaledSite R v) j‖ ≤ ∑ j, ‖z j‖ + R⁻¹ * siteNorm v := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => ‖z j‖) (mem_univ i), Function.update_self,
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]]
    linarith [norm_add_le (z i) (scaledSite R v)]
  have hv : 0 ≤ siteNorm v := norm_nonneg _
  have hR' : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
  have hb : |f (Function.update z i (z i + scaledSite R v))| ≤ (A + R⁻¹) * (1 + siteNorm v) := by
    refine (hf _).trans ?_
    nlinarith only [hs, hA, mul_nonneg hA0 hv, hR']
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ |q v| * ((A + R⁻¹) * (1 + siteNorm v)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring

omit [NeZero m] in
/-- An average of functions with Lipschitz constant one has the Lipschitz constant one (line 2139). -/
theorem isLipschitzTest_jumpTest (hR : 0 < R) (hq : StepMoment q) (hq0 : ∀ v, 0 ≤ q v) (hq1 : HasSum q 1) (hf : Growth f) (hl : IsLipschitzTest f) (i : Fin m) :
    IsLipschitzTest (jumpTest q R i f) := by
  constructor
  · intro z c
    refine tsum_congr fun v => ?_
    rw [← hl.1 (Function.update z i (z i + scaledSite R v)) c]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      exact add_right_comm _ _ _
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  · intro z z'
    rw [jumpTest, jumpTest, ← (summable_jumpTest hR hq hf i z).tsum_sub (summable_jumpTest hR hq hf i z'), ← Real.norm_eq_abs]
    have hs := hq1.mul_right (∑ j, ‖z j - z' j‖)
    rw [one_mul] at hs
    refine tsum_of_norm_bounded hs fun v => ?_
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hq0 v)]
    refine mul_le_mul_of_nonneg_left ((hl.2 _ _).trans_eq (sum_congr rfl fun j _ => ?_)) (hq0 v)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, add_sub_add_right_eq_sub]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]

omit [NeZero m] in
theorem abs_jumpTest_le_one (hq0 : ∀ v, 0 ≤ q v) (hq1 : HasSum q 1) (hf : ∀ z, |f z| ≤ 1) (i : Fin m) (z : Fin m → Space) : |jumpTest q R i f z| ≤ 1 := by
  rw [← Real.norm_eq_abs, jumpTest]
  refine tsum_of_norm_bounded hq1 fun v => ?_
  rw [norm_mul, Real.norm_of_nonneg (hq0 v)]
  exact mul_le_of_le_one_right (hq0 v) (hf _)

/-- A jump preserves the total mass. -/
theorem shapeMass_jump (hq : StepMoment q) (hq1 : HasSum q 1) (hw : HasMoment w) (hi : Invariant w) (i : Fin m) :
    shapeMass (jumpShape q i w) = shapeMass w := by
  have h := shapeIntegral_jump (R := 1) one_pos hq hw hi growth_one (fun _ _ => rfl) i
  have h1 : jumpTest q 1 i (fun _ : Fin m → Space => (1 : ℝ)) = fun _ => 1 := by
    funext z
    simp only [jumpTest, mul_one]
    exact hq1.tsum_eq
  rwa [h1, shapeIntegral_one, shapeIntegral_one] at h

end Phi44Eps.Proofs.NormFlow
