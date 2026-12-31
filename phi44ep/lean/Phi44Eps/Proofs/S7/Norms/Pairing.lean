module

public import Phi44Eps.Defs.S7.Shapes
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Norms given by classes of test functions

Paper `paper/phi44eps.tex`, lines 1911–1917 and 2128–2136. The two norms of (e.flow.norms) are suprema of the integrals over a class `T` of test functions. For the first
norm we take the functions that vanish if all points coincide ("we normalise `f`", line 2134). So both classes consist of functions of at most linear growth, and
every weight with a finite first moment, `HasMoment`, has a finite norm.

* `testNorm T R w`: the supremum over the class `T`, as a real number `classNorm T R w`.
* `IsTestClass T θ`: the properties of the class. A change of the unit of length by the factor `s` multiplies the norm by at most `θ s` (line 2129).
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.NormFlow

variable {m : ℕ}

theorem familyNorm_nonneg (x : Fin m → Site) : 0 ≤ familyNorm x := Real.iSup_nonneg fun _ => norm_nonneg _

theorem siteNorm_le_familyNorm (x : Fin m → Site) (i : Fin m) : siteNorm (x i) ≤ familyNorm x :=
  le_ciSup (Set.finite_range fun j => siteNorm (x j)).bddAbove i

/-- The weight `1 + max_i |x_i|` of line 2133. -/
noncomputable def size (x : Fin m → Site) : ℝ := 1 + familyNorm x

theorem one_le_size (x : Fin m → Site) : 1 ≤ size x := le_add_of_nonneg_right (familyNorm_nonneg x)

theorem size_pos (x : Fin m → Site) : 0 < size x := one_pos.trans_le (one_le_size x)

/-- The signed measure with the weights `w` has a finite first moment. -/
def HasMoment (w : (Fin m → Site) → ℝ) : Prop := Summable fun x : PinnedFamily Site m => |w x.1| * size x.1

/-- The norm in `ℓ¹` with the weight `size`. -/
noncomputable def momentNorm (w : (Fin m → Site) → ℝ) : ℝ := ∑' x : PinnedFamily Site m, |w x.1| * size x.1

theorem momentNorm_nonneg (w : (Fin m → Site) → ℝ) : 0 ≤ momentNorm w :=
  tsum_nonneg fun x => mul_nonneg (abs_nonneg _) (size_pos x.1).le

theorem HasMoment.add {v w : (Fin m → Site) → ℝ} (hv : HasMoment v) (hw : HasMoment w) : HasMoment fun x => v x + w x := by
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (size_pos x.1).le) (fun x => ?_) (Summable.add hv hw)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (size_pos x.1).le

theorem HasMoment.const_mul {w : (Fin m → Site) → ℝ} (hw : HasMoment w) (a : ℝ) : HasMoment fun x => a * w x := by
  refine (Summable.mul_left |a| hw).congr fun x => ?_
  rw [abs_mul, mul_assoc]

theorem HasMoment.sub {v w : (Fin m → Site) → ℝ} (hv : HasMoment v) (hw : HasMoment w) : HasMoment fun x => v x - w x := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hv.add (hw.const_mul (-1))

theorem HasMoment.sum {κ : Type*} (s : Finset κ) {w : κ → (Fin m → Site) → ℝ} (h : ∀ k ∈ s, HasMoment (w k)) :
    HasMoment fun x => ∑ k ∈ s, w k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasMoment]
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem HasMoment.summable {w : (Fin m → Site) → ℝ} (hw : HasMoment w) : Summable fun x : PinnedFamily Site m => w x.1 :=
  Summable.of_norm_bounded hw fun x => le_mul_of_one_le_right (abs_nonneg _) (one_le_size x.1)

/-- At most linear growth, with the constant one. -/
def Growth (f : (Fin m → Space) → ℝ) : Prop := ∀ z, |f z| ≤ 1 + ∑ i, ‖z i‖

/-- The constant for the change from the lattice to the unit `R`. -/
noncomputable def growthConst (m : ℕ) (R : ℝ) : ℝ := 1 + m * R⁻¹

theorem growthConst_nonneg {R : ℝ} (hR : 0 < R) : 0 ≤ growthConst m R := by unfold growthConst; positivity

theorem growth_scaled {R : ℝ} (hR : 0 < R) (x : Fin m → Site) :
    1 + ∑ i, ‖scaledSite R (x i)‖ ≤ growthConst m R * size x := by
  have hi (i : Fin m) : ‖scaledSite R (x i)‖ ≤ R⁻¹ * familyNorm x := by
    rw [scaledSite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    exact mul_le_mul_of_nonneg_left (siteNorm_le_familyNorm x i) (inv_nonneg.2 hR.le)
  have h := sum_le_sum fun i (_ : i ∈ univ) => hi i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h1 := familyNorm_nonneg x
  have h2 : 0 ≤ (m : ℝ) * R⁻¹ := by positivity
  unfold growthConst size
  nlinarith only [h, h1, h2]

variable {R : ℝ} {f : (Fin m → Space) → ℝ} {v w : (Fin m → Site) → ℝ}

theorem abs_integrand_le (hR : 0 < R) (hf : Growth f) (w : (Fin m → Site) → ℝ) (x : PinnedFamily Site m) :
    ‖w x.1 * f fun i => scaledSite R (x.1 i)‖ ≤ growthConst m R * (|w x.1| * size x.1) := by
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ |w x.1| * (growthConst m R * size x.1) := mul_le_mul_of_nonneg_left ((hf _).trans (growth_scaled hR x.1)) (abs_nonneg _)
    _ = _ := by ring

theorem summable_integrand (hR : 0 < R) (hf : Growth f) (hw : HasMoment w) :
    Summable fun x : PinnedFamily Site m => w x.1 * f fun i => scaledSite R (x.1 i) :=
  Summable.of_norm_bounded (Summable.mul_left _ hw) (abs_integrand_le hR hf w)

theorem abs_shapeIntegral_le (hR : 0 < R) (hf : Growth f) (hw : HasMoment w) : |shapeIntegral R w f| ≤ growthConst m R * momentNorm w := by
  rw [momentNorm, ← tsum_mul_left]
  exact tsum_of_norm_bounded (Summable.mul_left _ hw).hasSum (abs_integrand_le hR hf w)

theorem shapeIntegral_add (hR : 0 < R) (hf : Growth f) (hv : HasMoment v) (hw : HasMoment w) :
    shapeIntegral R (fun x => v x + w x) f = shapeIntegral R v f + shapeIntegral R w f := by
  rw [shapeIntegral, shapeIntegral, shapeIntegral, ← (summable_integrand hR hf hv).tsum_add (summable_integrand hR hf hw)]
  exact tsum_congr fun x => add_mul _ _ _

theorem shapeIntegral_const_mul (a : ℝ) (w : (Fin m → Site) → ℝ) (f : (Fin m → Space) → ℝ) :
    shapeIntegral R (fun x => a * w x) f = a * shapeIntegral R w f := by
  rw [shapeIntegral, shapeIntegral, ← tsum_mul_left]
  exact tsum_congr fun x => mul_assoc _ _ _

theorem shapeIntegral_sub (hR : 0 < R) (hf : Growth f) (hv : HasMoment v) (hw : HasMoment w) :
    shapeIntegral R (fun x => v x - w x) f = shapeIntegral R v f - shapeIntegral R w f := by
  rw [shapeIntegral, shapeIntegral, shapeIntegral, ← (summable_integrand hR hf hv).tsum_sub (summable_integrand hR hf hw)]
  exact tsum_congr fun x => sub_mul _ _ _

theorem shapeIntegral_sum (hR : 0 < R) (hf : Growth f) {κ : Type*} (s : Finset κ) {w : κ → (Fin m → Site) → ℝ} (h : ∀ k ∈ s, HasMoment (w k)) :
    shapeIntegral R (fun x => ∑ k ∈ s, w k x) f = ∑ k ∈ s, shapeIntegral R (w k) f := by
  simp only [shapeIntegral, sum_mul]
  exact Summable.tsum_finsetSum fun k hk => summable_integrand hR hf (h k hk)

/-- The total mass is the integral of the function one. -/
theorem shapeIntegral_one (R : ℝ) (w : (Fin m → Site) → ℝ) : shapeIntegral R w (fun _ => 1) = shapeMass w := by
  simp only [shapeIntegral, shapeMass, mul_one]

theorem growth_one : Growth fun _ : Fin m → Space => (1 : ℝ) := fun z => by
  rw [abs_one]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)

/-! ### Classes of test functions -/

/-- The supremum of the integrals over a class of test functions, in `[0,∞]`. -/
noncomputable def testNorm (T : Set ((Fin m → Space) → ℝ)) (R : ℝ) (w : (Fin m → Site) → ℝ) : ℝ≥0∞ :=
  ⨆ (f : (Fin m → Space) → ℝ) (_ : f ∈ T), ENNReal.ofReal (shapeIntegral R w f)

/-- The same as a real number. -/
noncomputable def classNorm (T : Set ((Fin m → Space) → ℝ)) (R : ℝ) (w : (Fin m → Site) → ℝ) : ℝ := (testNorm T R w).toReal

/-- A class of test functions of linear growth; `θ s` is the factor for the change of the unit of length by `s` (line 2129). -/
structure IsTestClass (T : Set ((Fin m → Space) → ℝ)) (θ : ℝ → ℝ) : Prop where
  growth : ∀ f ∈ T, Growth f
  scale_pos : ∀ s, 0 < s → 0 < θ s
  scale : ∀ s, 0 < s → ∀ f ∈ T, ∃ h ∈ T, ∀ z, f (fun i => s • z i) = θ s * h z

variable {T : Set ((Fin m → Space) → ℝ)} {θ : ℝ → ℝ}

theorem testNorm_le {A : ℝ} (h : ∀ f ∈ T, shapeIntegral R w f ≤ A) : testNorm T R w ≤ ENNReal.ofReal A :=
  iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal (h f hf)

theorem classNorm_nonneg (T : Set ((Fin m → Space) → ℝ)) (R : ℝ) (w : (Fin m → Site) → ℝ) : 0 ≤ classNorm T R w := ENNReal.toReal_nonneg

theorem classNorm_le {A : ℝ} (hA : 0 ≤ A) (h : ∀ f ∈ T, shapeIntegral R w f ≤ A) : classNorm T R w ≤ A :=
  ENNReal.toReal_le_of_le_ofReal hA (testNorm_le h)

theorem IsTestClass.testNorm_lt_top (hT : IsTestClass T θ) (hR : 0 < R) (hw : HasMoment w) : testNorm T R w < ⊤ :=
  (testNorm_le fun f hf => (le_abs_self _).trans (abs_shapeIntegral_le hR (hT.growth f hf) hw)).trans_lt ENNReal.ofReal_lt_top

theorem IsTestClass.le_classNorm (hT : IsTestClass T θ) (hR : 0 < R) (hw : HasMoment w) (hf : f ∈ T) : shapeIntegral R w f ≤ classNorm T R w := by
  rw [classNorm, ← ENNReal.ofReal_le_iff_le_toReal (hT.testNorm_lt_top hR hw).ne]
  exact le_iSup₂ (f := fun (f : (Fin m → Space) → ℝ) (_ : f ∈ T) => ENNReal.ofReal (shapeIntegral R w f)) f hf

/-- Two weights that are close in `ℓ¹` have norms that are close. -/
theorem IsTestClass.classNorm_le_add (hT : IsTestClass T θ) (hR : 0 < R) (hv : HasMoment v) (hw : HasMoment w) :
    classNorm T R v ≤ classNorm T R w + growthConst m R * momentNorm fun x => v x - w x := by
  refine classNorm_le (add_nonneg (classNorm_nonneg _ _ _) (mul_nonneg (growthConst_nonneg hR) (momentNorm_nonneg _))) fun f hf => ?_
  have h1 := shapeIntegral_sub hR (hT.growth f hf) hv hw
  have h2 := (le_abs_self _).trans (abs_shapeIntegral_le hR (hT.growth f hf) (hv.sub hw))
  have h3 := hT.le_classNorm hR hw hf
  linarith

/-- The change of the unit of length (line 2129). -/
theorem IsTestClass.classNorm_scale (hT : IsTestClass T θ) (hR : 0 < R) {r : ℝ} (hr : 0 < r) (hw : HasMoment w) :
    classNorm T r w ≤ θ (R / r) * classNorm T R w := by
  have hs : 0 < R / r := div_pos hR hr
  refine classNorm_le (mul_nonneg (hT.scale_pos _ hs).le (classNorm_nonneg _ _ _)) fun f hf => ?_
  obtain ⟨h, hh, he⟩ := hT.scale _ hs f hf
  have hx (y : Site) : scaledSite r y = (R / r) • scaledSite R y := by
    rw [scaledSite, scaledSite, smul_smul]
    congr 1
    field_simp
  have h1 : shapeIntegral r w f = θ (R / r) * shapeIntegral R w h := by
    rw [shapeIntegral, shapeIntegral, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [hx]
    rw [he fun i => scaledSite R (x.1 i)]
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (hT.le_classNorm hR hw hh) (hT.scale_pos _ hs).le

end Phi44Eps.Proofs.NormFlow
