module

public import SigmaModel.Statements.Loc.Tiles
import SigmaModel.Proofs.Bg.Oper.Chessboard.Chessboard
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The chessboard estimate for the observation law

Proves `SigmaModel.LocChessboardLaw.Stmt` at L2799–L2805. The alternating tile views
turn the two bond cuts into chessboard reflections. The estimate allows vanishing
tests as used at L3229.

The reflected-form expansion adapts the sigma-model proof in
`SigmaModel/Proofs/Reflection/Form/Plane.lean`.
-/

public section

open Finset MeasureTheory
namespace SigmaModel
namespace LocChessboardLaw

private def tileScale (a W : ℕ) : ZMod (2 * a) →+ ZMod (2 * a * W) :=
  ZMod.lift (2 * a) ⟨{
    toFun := fun k => (W : ZMod (2 * a * W)) * (k : ZMod (2 * a * W))
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add]
  }, by
    change (W : ZMod (2 * a * W)) * (((2 * a : ℕ) : ℤ) : ZMod (2 * a * W)) = 0
    rw [Int.cast_natCast, mul_comm, ← Nat.cast_mul, ZMod.natCast_self]⟩

private theorem tileScale_nat (a W k : ℕ) :
    tileScale a W (k : ZMod (2 * a)) = (W * k : ℕ) := by
  rw [← Int.cast_natCast (R := ZMod (2 * a)), tileScale, ZMod.lift_coe]
  change (W : ZMod (2 * a * W)) * ((k : ℤ) : ZMod (2 * a * W)) = (W * k : ℕ)
  simp

private theorem reflect_involutive {a : ℕ} (c : ZMod (2 * a)) :
    Function.Involutive (Bg.Chessboard.reflect c) := by
  intro x
  unfold Bg.Chessboard.reflect
  ring

private theorem reflect_half {a : ℕ} [NeZero a] (c x : ZMod (2 * a)) :
    ((Bg.Chessboard.reflect c x - c).val < a) ↔ ¬ (x - c).val < a := by
  let k := (x - c).val
  have hk : k < 2 * a := ZMod.val_lt _
  have hz : ((2 * a - 1 - k : ℕ) : ZMod (2 * a)) + (k : ZMod (2 * a)) + 1 = 0 := by
    have he : 2 * a - 1 - k + k + 1 = 2 * a := by omega
    simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] using
      congrArg (fun j : ℕ => (j : ZMod (2 * a))) he
  have hr : Bg.Chessboard.reflect c x - c = ((2 * a - 1 - k : ℕ) : ZMod (2 * a)) := by
    calc
      Bg.Chessboard.reflect c x - c = -1 - (x - c) := by unfold Bg.Chessboard.reflect; ring
      _ = -1 - (k : ZMod (2 * a)) := by rw [show (k : ZMod (2 * a)) = x - c from
        ZMod.natCast_zmod_val _]
      _ = _ := by linear_combination -hz
  change (Bg.Chessboard.reflect c x - c).val < a ↔ ¬ k < a
  rw [hr, ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem reflect_parity {a : ℕ} [NeZero a] (c x : ZMod (2 * a)) :
    (Bg.Chessboard.reflect c x).val % 2 + x.val % 2 = 1 := by
  let f := ZMod.castHom (show 2 ∣ 2 * a from ⟨a, rfl⟩) (ZMod 2)
  have hf (y : ZMod (2 * a)) : (f y).val = y.val % 2 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
    exact ZMod.val_natCast _ _
  have hflip : f (Bg.Chessboard.reflect c x) = 1 - f x := by
    rw [Bg.Chessboard.reflect, map_sub, map_sub, map_mul, map_one, map_ofNat]
    have hz : (2 : ZMod 2) = 0 := by decide
    have hn : (0 : ZMod 2) - 1 = 1 := by decide
    rw [hz, zero_mul, hn]
  have hy := ZMod.val_lt (f x)
  have hle : (f x).val ≤ (1 : ZMod 2).val := by
    change (f x).val ≤ 1
    omega
  rw [← hf, ← hf, hflip, ZMod.val_sub hle]
  change 1 - (f x).val + (f x).val = 1
  omega

private def tileSlot {a W : ℕ} (x : ZMod (2 * a)) (i : Fin W) : ℕ :=
  if (x.val % 2 == 1) then W - 1 - i.val else i.val

private theorem tileSlot_lt {a W : ℕ} (x : ZMod (2 * a)) (i : Fin W) :
    tileSlot x i < W := by
  have hi := i.isLt
  unfold tileSlot
  split <;> omega

private theorem tileSlot_reflect {a W : ℕ} [NeZero a] (c x : ZMod (2 * a)) (i : Fin W) :
    tileSlot (Bg.Chessboard.reflect c x) i + tileSlot x i + 1 = W := by
  have hp := reflect_parity c x
  have hi := i.isLt
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h
  · have hr : (Bg.Chessboard.reflect c x).val % 2 = 1 := by omega
    simp only [tileSlot, hr, h, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false,
      Nat.reduceBEq]
    omega
  · have hr : (Bg.Chessboard.reflect c x).val % 2 = 0 := by omega
    simp only [tileSlot, hr, h, beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false,
      Nat.reduceBEq]
    omega

private def tileCoord {a W : ℕ} (o : ZMod (2 * a * W)) (x : ZMod (2 * a)) (i : Fin W) :
    ZMod (2 * a * W) :=
  o + (W * x.val : ℕ) + (tileSlot x i : ℕ)

private theorem tileCoord_reflect {a W : ℕ} [NeZero a] (o : ZMod (2 * a * W))
    (c x : ZMod (2 * a)) (i : Fin W) :
    2 * (o + (W * c.val : ℕ)) - 1 - tileCoord o x i =
      tileCoord o (Bg.Chessboard.reflect c x) i := by
  have hscale (y : ZMod (2 * a)) : tileScale a W y = (W * y.val : ℕ) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y, tileScale_nat]
  have h : tileScale a W (Bg.Chessboard.reflect c x) =
      2 * tileScale a W c - (W : ZMod (2 * a * W)) - tileScale a W x := by
    have hone : tileScale a W (1 : ZMod (2 * a)) = (W : ZMod (2 * a * W)) := by
      simpa only [Nat.cast_one, Nat.mul_one] using tileScale_nat a W 1
    simp only [Bg.Chessboard.reflect, two_mul, map_sub, map_add, hone]
  rw [hscale, hscale, hscale] at h
  have hslot : (tileSlot (Bg.Chessboard.reflect c x) i : ZMod (2 * a * W)) +
      (tileSlot x i : ZMod (2 * a * W)) + 1 = (W : ZMod (2 * a * W)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun j : ℕ => (j : ZMod (2 * a * W))) (tileSlot_reflect c x i)
  unfold tileCoord
  linear_combination -h - hslot

private theorem tileCoord_half {a W : ℕ} [NeZero a] (o : ZMod (2 * a * W))
    (c x : ZMod (2 * a)) (i : Fin W) (hx : (x - c).val < a) :
    (tileCoord o x i - (o + (W * c.val : ℕ))).val < 2 * a * W / 2 := by
  let k := (x - c).val
  have hscale (y : ZMod (2 * a)) : tileScale a W y = (W * y.val : ℕ) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y, tileScale_nat]
  have hs : ((W * x.val : ℕ) : ZMod (2 * a * W)) - (W * c.val : ℕ) = (W * k : ℕ) := by
    rw [← hscale, ← hscale, ← map_sub, hscale]
  have he : tileCoord o x i - (o + (W * c.val : ℕ)) =
      ((W * k + tileSlot x i : ℕ) : ZMod (2 * a * W)) := by
    rw [Nat.cast_add, ← hs, tileCoord]
    ring
  have hk : k + 1 ≤ a := hx
  have hm := Nat.mul_le_mul_left W hk
  have hi := tileSlot_lt x i
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm W a] at hm
  have hlt : W * k + tileSlot x i < a * W := by omega
  rw [he, ZMod.val_natCast_of_lt (by rw [Nat.mul_assoc]; omega), Nat.mul_assoc]
  omega


section ReflectedForm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private noncomputable def reflectedForm (μ : Measure Ω) (R : Ω → Ω) (f g : Ω → ℝ) : ℝ :=
  ∫ q, f q * g (R q) ∂μ

private theorem integrable_reflected_pair {R : Ω → Ω} (hR : Measurable R)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C, ∀ q, |f q| ≤ C) (bg : ∃ C, ∀ q, |g q| ≤ C) :
    Integrable (fun q => f q * g (R q)) μ := by
  obtain ⟨C, hC⟩ := bf
  obtain ⟨D, hD⟩ := bg
  refine Integrable.of_bound (C := C * D) (hf.mul (hg.comp hR)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC q) (hD (R q)) (abs_nonneg _) ((abs_nonneg _).trans (hC q))

omit [IsFiniteMeasure μ] in
private theorem reflectedForm_symm {R : Ω → Ω} (hR : Measurable R)
    (hmap : μ.map R = μ) (hinv : Function.Involutive R)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    reflectedForm μ R g f = reflectedForm μ R f g := by
  have h := integral_map (μ := μ) hR.aemeasurable (hf.mul (hg.comp hR)).aestronglyMeasurable
  rw [hmap] at h
  unfold reflectedForm
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) h.symm
  change g q * f (R q) = f (R q) * g (R (R q))
  rw [hinv, mul_comm]

private theorem reflectedForm_affine {R : Ω → Ω} (hR : Measurable R)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C, ∀ q, |f q| ≤ C) (bg : ∃ C, ∀ q, |g q| ≤ C) (s : ℝ) :
    reflectedForm μ R (fun q => f q + s * g q) (fun q => f q + s * g q) =
      reflectedForm μ R g g * (s * s) +
        (reflectedForm μ R f g + reflectedForm μ R g f) * s + reflectedForm μ R f f := by
  have iFF := integrable_reflected_pair (μ := μ) hR hf hf bf bf
  have iFG := integrable_reflected_pair (μ := μ) hR hf hg bf bg
  have iGF := integrable_reflected_pair (μ := μ) hR hg hf bg bf
  have iGG := integrable_reflected_pair (μ := μ) hR hg hg bg bg
  unfold reflectedForm
  calc
    _ = ∫ q, (s * s) * (g q * g (R q)) +
        s * (f q * g (R q) + g q * f (R q)) + f q * f (R q) ∂μ := by
      congr 1
      funext q
      ring
    _ = _ := by
      have i₁ := iGG.const_mul (s * s)
      have i₂ := (iFG.add iGF).const_mul s
      have hadd := integral_add (i₁.add i₂) iFF
      have hsum := integral_add i₁ i₂
      have hcross := integral_add iFG iGF
      simp only [Pi.add_apply] at hadd hsum hcross
      rw [hadd, hsum, integral_const_mul, integral_const_mul, hcross]
      ring

end ReflectedForm

private theorem reflected_cauchySchwarz {ι : Type*} {n : ℕ}
    {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    {R : Config ι n → Config ι n} (hR : Measurable R) (hmap : μ.map R = μ)
    (hinv : Function.Involutive R) {A : Set ι}
    (hpos : ∀ f : Config ι n → ℝ, Measurable f → (∃ C, ∀ q, |f q| ≤ C) →
      DependsOn f A → 0 ≤ reflectedForm μ R f f)
    {f g : Config ι n → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C, ∀ q, |f q| ≤ C) (bg : ∃ C, ∀ q, |g q| ≤ C)
    (df : DependsOn f A) (dg : DependsOn g A) :
    reflectedForm μ R f g ^ 2 ≤ reflectedForm μ R f f * reflectedForm μ R g g := by
  have hquad (s : ℝ) : 0 ≤ reflectedForm μ R g g * (s * s) +
      (reflectedForm μ R f g + reflectedForm μ R g f) * s + reflectedForm μ R f f := by
    rw [← reflectedForm_affine hR hf hg bf bg s]
    refine hpos _ (hf.add (measurable_const.mul hg)) ?_ ?_
    · obtain ⟨C, hC⟩ := bf
      obtain ⟨D, hD⟩ := bg
      refine ⟨C + |s| * D, fun q => ?_⟩
      exact (abs_add_le ..).trans (by rw [abs_mul]; gcongr; exacts [hC q, hD q])
    · intro q r he
      change f q + s * g q = f r + s * g r
      rw [df he, dg he]
  have hdisc := discrim_le_zero hquad
  rw [discrim, reflectedForm_symm hR hmap hinv hf hg] at hdisc
  nlinarith only [hdisc]


section CutProducts

variable {ι κ E : Type*} [Fintype ι] {n : ℕ}
variable (p : ι → Prop) [DecidablePred p]
variable (view : ι → Config κ n → E)

private def halfProduct (F : ι → E → ℝ) (q : Config κ n) : ℝ :=
  ∏ z ∈ univ.filter p, F z (view z q)

private theorem halfProduct_properties [MeasurableSpace E] {A : Set κ}
    (hview : ∀ z, Measurable (view z)) (hdep : ∀ z, p z → DependsOn (view z) A)
    (F : ι → E → ℝ) (hf : ∀ z, Measurable (F z))
    (bf : ∀ z, ∃ C, ∀ u, 0 ≤ F z u ∧ F z u ≤ C) :
    Measurable (halfProduct p view F) ∧ (∃ C, ∀ q, |halfProduct p view F q| ≤ C) ∧
      DependsOn (halfProduct p view F) A := by
  classical
  choose C hC using bf
  refine ⟨(univ.filter p).measurable_prod fun z _ => (hf z).comp (hview z), ?_, ?_⟩
  · refine ⟨∏ z ∈ univ.filter p, C z, fun q => ?_⟩
    have hnonneg (z : ι) (_ : z ∈ univ.filter p) : 0 ≤ F z (view z q) := (hC z _).1
    rw [halfProduct, abs_of_nonneg (prod_nonneg hnonneg)]
    exact prod_le_prod₀ hnonneg (fun z _ => (hC z _).2)
  · intro q q' he
    refine prod_congr rfl fun z hz => ?_
    rw [hdep z (mem_filter.1 hz).2 he]

private theorem split_tile_product (r : Equiv.Perm ι) (hinv : Function.Involutive r)
    (hhalf : ∀ z, p (r z) ↔ ¬ p z)
    {R : Config κ n → Config κ n} (hview : ∀ z q, view (r z) q = view z (R q))
    (F G : ι → E → ℝ) (q : Config κ n) :
    (∏ z, (if p z then F z else G (r z)) (view z q)) =
      halfProduct p view F q * halfProduct p view G (R q) := by
  rw [← prod_filter_mul_prod_filter_not univ p (fun z =>
    (if p z then F z else G (r z)) (view z q)), halfProduct, halfProduct]
  congr 1
  · exact prod_congr rfl fun z hz => by rw [ite_eq_left (mem_filter.1 hz).2]
  · symm
    refine Finset.prod_equiv r (fun z => ?_) (fun z hz => ?_)
    · simp [hhalf z]
    · have hz' := (mem_filter.1 hz).2
      have hrz : ¬ p (r z) := fun h => (hhalf z).1 h hz'
      rw [ite_eq_right hrz, hinv, hview]

private theorem cut_product_bound [MeasurableSpace E] {A : Set κ}
    {μ : Measure (Config κ n)} [IsFiniteMeasure μ]
    {R : Config κ n → Config κ n} (hR : Measurable R) (hmap : μ.map R = μ)
    (hinv : Function.Involutive R)
    (hpos : ∀ f : Config κ n → ℝ, Measurable f → (∃ C, ∀ q, |f q| ≤ C) →
      DependsOn f A → 0 ≤ reflectedForm μ R f f)
    (r : Equiv.Perm ι) (hr : Function.Involutive r) (hhalf : ∀ z, p (r z) ↔ ¬ p z)
    (hreflect : ∀ z q, view (r z) q = view z (R q))
    (hview : ∀ z, Measurable (view z)) (hdep : ∀ z, p z → DependsOn (view z) A)
    (F : ι → E → ℝ) (hf : ∀ z, Measurable (F z))
    (bf : ∀ z, ∃ C, ∀ u, 0 ≤ F z u ∧ F z u ≤ C) :
    let I := fun (G : ι → E → ℝ) => ∫ q, ∏ z, G z (view z q) ∂μ
    I F ^ 2 ≤ I (fun z => if p z then F z else F (r z)) *
      I (fun z => if p z then F (r z) else F z) := by
  let G : ι → E → ℝ := fun z => F (r z)
  obtain ⟨hFM, hFB, hFD⟩ := halfProduct_properties p view hview hdep F hf bf
  obtain ⟨hGM, hGB, hGD⟩ :=
    halfProduct_properties p view hview hdep G (fun z => hf (r z)) (fun z => bf (r z))
  have hcs := reflected_cauchySchwarz hR hmap hinv hpos hFM hGM hFB hGB hFD hGD
  have hsplit := split_tile_product p view r hr hhalf hreflect
  have hleft (q : Config κ n) :
      (∏ z, F z (view z q)) = halfProduct p view F q * halfProduct p view G (R q) := by
    rw [← hsplit F G]
    refine prod_congr rfl fun z _ => ?_
    simp [G, hr z]
  have hright (q : Config κ n) :
      (∏ z, (if p z then F (r z) else F z) (view z q)) =
        halfProduct p view G q * halfProduct p view G (R q) := by
    rw [← hsplit G G]
    exact prod_congr rfl fun z _ => by simp [G, hr z]
  simpa only [reflectedForm, ← hleft, ← hsplit F F, ← hright] using hcs

end CutProducts


private def cutOrigin {a b : ℕ} (W : ℕ) (o : Site (2 * a * W) (2 * b * W))
    (c : Site (2 * a) (2 * b)) : Site (2 * a * W) (2 * b * W) :=
  (o.1 + (W * c.1.val : ℕ), o.2 + (W * c.2.val : ℕ))

private def tileReflect {a b : ℕ} (c : Site (2 * a) (2 * b)) (d : Fin 2)
    (z : Site (2 * a) (2 * b)) : Site (2 * a) (2 * b) :=
  if d = 0 then (Bg.Chessboard.reflect c.1 z.1, z.2)
  else (z.1, Bg.Chessboard.reflect c.2 z.2)

private theorem tileReflect_involutive {a b : ℕ} (c : Site (2 * a) (2 * b)) (d : Fin 2) :
    Function.Involutive (tileReflect c d) := by
  intro z
  by_cases hd : d = 0
  · simp [tileReflect, hd, reflect_involutive c.1 z.1]
  · simp [tileReflect, hd, reflect_involutive c.2 z.2]

private def tileReflectPerm {a b : ℕ} (c : Site (2 * a) (2 * b)) (d : Fin 2) :
    Equiv.Perm (Site (2 * a) (2 * b)) where
  toFun := tileReflect c d
  invFun := tileReflect c d
  left_inv := tileReflect_involutive c d
  right_inv := tileReflect_involutive c d

private def tileHalf {a b : ℕ} (c : Site (2 * a) (2 * b)) (d : Fin 2)
    (z : Site (2 * a) (2 * b)) : Prop :=
  if d = 0 then (z.1 - c.1).val < a else (z.2 - c.2).val < b

private theorem tileReflect_half {a b : ℕ} [NeZero a] [NeZero b]
    (c : Site (2 * a) (2 * b)) (d : Fin 2) (z : Site (2 * a) (2 * b)) :
    tileHalf c d (tileReflect c d z) ↔ ¬ tileHalf c d z := by
  by_cases hd : d = 0
  · simpa only [tileHalf, tileReflect, ite_eq_left hd] using reflect_half c.1 z.1
  · simpa only [tileHalf, tileReflect, ite_eq_right hd] using reflect_half c.2 z.2

private theorem bondReflection_involutive {t w : ℕ} (o : Site t w) (d : Fin 2) :
    Function.Involutive (locBondReflection o d) := by
  intro z
  by_cases hd : d = 0 <;> simp only [locBondReflection, hd, ite_true, ite_false] <;>
    apply Prod.ext <;> dsimp <;> ring

private theorem mirrorTile_reflection {a b W n : ℕ} [NeZero a] [NeZero b]
    (o : Site (2 * a * W) (2 * b * W)) (c : Site (2 * a) (2 * b)) (d : Fin 2)
    (z : Site (2 * a) (2 * b)) (q : Config (Site (2 * a * W) (2 * b * W)) n) :
    locMirrorTile W o (tileReflect c d z) q =
      locMirrorTile W o z (q ∘ locBondReflection (cutOrigin W o c) d) := by
  funext i
  change q (tileCoord o.1 (tileReflect c d z).1 i.1, tileCoord o.2 (tileReflect c d z).2 i.2)
    = q (locBondReflection (cutOrigin W o c) d (tileCoord o.1 z.1 i.1, tileCoord o.2 z.2 i.2))
  by_cases hd : d = 0
  · simp only [tileReflect, locBondReflection, cutOrigin, ite_eq_left hd]
    rw [tileCoord_reflect]
  · simp only [tileReflect, locBondReflection, cutOrigin, ite_eq_right hd]
    rw [tileCoord_reflect]

private theorem mirrorTile_dependsOn {a b W n : ℕ} [NeZero a] [NeZero b]
    (o : Site (2 * a * W) (2 * b * W)) (c : Site (2 * a) (2 * b)) (d : Fin 2)
    (z : Site (2 * a) (2 * b)) (hz : tileHalf c d z) :
    DependsOn (locMirrorTile (n := n) W o z) (locCutHalf (cutOrigin W o c) d) := by
  intro q q' h
  funext i
  change q (tileCoord o.1 z.1 i.1, tileCoord o.2 z.2 i.2) =
    q' (tileCoord o.1 z.1 i.1, tileCoord o.2 z.2 i.2)
  apply h
  by_cases hd : d = 0
  · have hz' : (z.1 - c.1).val < a := by simpa only [tileHalf, ite_eq_left hd] using hz
    simpa only [locCutHalf, Set.mem_ofPred_eq, ite_eq_left hd, cutOrigin] using
      tileCoord_half o.1 c.1 z.1 i.1 hz'
  · have hz' : (z.2 - c.2).val < b := by simpa only [tileHalf, ite_eq_right hd] using hz
    simpa only [locCutHalf, Set.mem_ofPred_eq, ite_eq_right hd, cutOrigin] using
      tileCoord_half o.2 c.2 z.2 i.2 hz'

private theorem measurable_mirrorTile {a b t w W n : ℕ} (o : Site t w)
    (z : Site (2 * a) (2 * b)) : Measurable (locMirrorTile (n := n) W o z) :=
  Measurable.of_eval fun _ => measurable_pi_apply _


private instance {a b : ℕ} (c : Site (2 * a) (2 * b)) (d : Fin 2)
    (z : Site (2 * a) (2 * b)) : Decidable (tileHalf c d z) := by
  unfold tileHalf
  split <;> infer_instance

private theorem tileHalf_ite_first {a b : ℕ} {T : Type*} (c z : Site (2 * a) (2 * b))
    (u v : T) :
    (if tileHalf c 0 z then u else v) = (if (z.1 - c.1).val < a then u else v) := by
  by_cases h : (z.1 - c.1).val < a <;> simp [tileHalf, h]

private theorem tileHalf_ite_second {a b : ℕ} {T : Type*} (c z : Site (2 * a) (2 * b))
    (u v : T) :
    (if tileHalf c 1 z then u else v) = (if (z.2 - c.2).val < b then u else v) := by
  by_cases h : (z.2 - c.2).val < b <;> simp [tileHalf, h]

private theorem tileIntegral_cut {a b W n : ℕ} [NeZero a] [NeZero b]
    (μ : Measure (Config (Site (2 * a * W) (2 * b * W)) n)) [IsFiniteMeasure μ]
    (o : Site (2 * a * W) (2 * b * W)) (c : Site (2 * a) (2 * b)) (d : Fin 2)
    (hmap : μ.map (fun q => q ∘ locBondReflection (cutOrigin W o c) d) = μ)
    (hpos : ∀ f : Config (Site (2 * a * W) (2 * b * W)) n → ℝ,
      Measurable f → (∃ C, ∀ q, |f q| ≤ C) → DependsOn f (locCutHalf (cutOrigin W o c) d) →
      0 ≤ ∫ q, f q * f (q ∘ locBondReflection (cutOrigin W o c) d) ∂μ)
    (F : Site (2 * a) (2 * b) → LocTileTest W n) (hF : ∀ z, (F z).IsAdmissible) :
    let I := fun (G : Site (2 * a) (2 * b) → LocTileTest W n) =>
      ∫ q, ∏ z, G z (locMirrorTile W o z q) ∂μ
    I F ^ 2 ≤ I (fun z => if tileHalf c d z then F z else F (tileReflect c d z)) *
      I (fun z => if tileHalf c d z then F (tileReflect c d z) else F z) := by
  refine cut_product_bound (tileHalf c d) (locMirrorTile W o) ?_ hmap ?_ hpos
    (tileReflectPerm c d) (tileReflect_involutive c d) (tileReflect_half c d)
    (mirrorTile_reflection o c d) (measurable_mirrorTile o) (mirrorTile_dependsOn o c d)
    F (fun z => (hF z).1) (fun z => (hF z).2)
  · exact Measurable.of_eval fun _ => measurable_pi_apply _
  · intro q
    funext x
    exact congrArg q (bondReflection_involutive (cutOrigin W o c) d x)

end LocChessboardLaw

theorem LocChessboardLaw.proof : LocChessboardLaw.Stmt := by
  classical
  intro n a b W ha hb _ _ μ hμ hmap hpos o F hF
  let Test := {g : LocTileTest W n // g.IsAdmissible}
  let Φ (f : ZMod (2 * a) → ZMod (2 * b) → Test) : ℝ :=
    ∫ q, ∏ z : Site (2 * a) (2 * b), (f z.1 z.2).val (locMirrorTile W o z q) ∂μ
  have h0 (f : ZMod (2 * a) → ZMod (2 * b) → Test) : 0 ≤ Φ f := by
    exact integral_nonneg fun q => prod_nonneg fun z _ => ((f z.1 z.2).2.2.choose_spec _).1
  have hv (c : ZMod (2 * a)) (f : ZMod (2 * a) → ZMod (2 * b) → Test) :
      Φ f ^ 2 ≤ Φ (Bg.Chessboard.plus c f) * Φ (Bg.Chessboard.minus c f) := by
    have h := LocChessboardLaw.tileIntegral_cut μ o (c, 0) 0 (hmap _ _) (hpos _ _)
      (fun z => (f z.1 z.2).val) (fun z => (f z.1 z.2).property)
    simpa [Φ, Bg.Chessboard.plus, Bg.Chessboard.minus, LocChessboardLaw.tileHalf_ite_first,
      LocChessboardLaw.tileReflect, ite_apply, apply_ite] using h
  have hh (c : ZMod (2 * b)) (f : ZMod (2 * a) → ZMod (2 * b) → Test) :
      Φ f ^ 2 ≤ Φ (fun x => Bg.Chessboard.plus c (f x)) *
        Φ (fun x => Bg.Chessboard.minus c (f x)) := by
    have h := LocChessboardLaw.tileIntegral_cut μ o (0, c) 1 (hmap _ _) (hpos _ _)
      (fun z => (f z.1 z.2).val) (fun z => (f z.1 z.2).property)
    simpa [Φ, Bg.Chessboard.plus, Bg.Chessboard.minus, LocChessboardLaw.tileHalf_ite_second,
      LocChessboardLaw.tileReflect, apply_ite] using h
  let A (x : ZMod (2 * a)) (y : ZMod (2 * b)) : Test := ⟨F (x, y), hF (x, y)⟩
  change Φ A ^ (2 * a * (2 * b)) ≤ ∏ z : Site (2 * a) (2 * b), Φ (fun _ _ => A z.1 z.2)
  rw [Fintype.prod_prod_type]
  exact Bg.Chessboard.proof a b Test Φ h0 hv hh A

end SigmaModel
