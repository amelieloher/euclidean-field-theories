module

public import SigmaModel.Statements.Del.Profiles
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Del.InsertionGeometry.Conditional

/-!
# DelInsertionGeometry (P2:L3900-3906, L3939, L3992-3999)

The inserted profile with a tangent frame at the base spin is a unit vector which is never
opposite to the base, so the shortest rotation is a rotation at every site. The base site lies
outside radius `2Ds`, hence its spin is unchanged and the product area is preserved by
conditioning on it.
-/

public section

open MeasureTheory

namespace SigmaModel

open Compact Del Bg Shortest

namespace DelInsertionGeometry

/-- The cross product on `Amb 3`. -/
private def cr (a b : Amb 3) : Amb 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

private theorem inner_eq_dot (a b : Amb 3) :
    inner ℝ a b = dotProduct (WithLp.ofLp a) (WithLp.ofLp b) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem inner_left_cr (a b : Amb 3) : inner ℝ a (cr a b) = 0 := by
  rw [inner_eq_dot]
  exact dot_self_cross _ _

private theorem inner_right_cr (a b : Amb 3) : inner ℝ b (cr a b) = 0 := by
  rw [inner_eq_dot]
  exact dot_cross_self _ _

private theorem inner_cr_cr (a b c d : Amb 3) :
    inner ℝ (cr a b) (cr c d) = inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
  simp only [inner_eq_dot]
  exact cross_dot_cross _ _ _ _

private theorem continuous_cr : Continuous fun p : Amb 3 × Amb 3 => cr p.1 p.2 := by
  unfold cr
  simp only [cross_apply]
  fun_prop

/-- The squared norm and the third coordinate of a combination of an orthonormal triple. -/
private theorem norm_sq_triple {a c b : Amb 3} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hb : ‖b‖ = 1)
    (hac : inner ℝ a c = 0) (hab : inner ℝ a b = 0) (hcb : inner ℝ c b = 0) (x y z : ℝ) :
    ‖x • a + y • c + z • b‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      inner ℝ b (x • a + y • c + z • b) = z := by
  constructor
  · rw [norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, ha, hb, hc, hac, hab, hcb, mul_one, mul_zero, add_zero, sq_abs]
  · rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm a b, real_inner_comm c b, hab, hcb,
      real_inner_self_eq_norm_sq, hb]
    ring

/-- With `a` the frame vector and `c = b × a`, the triple `(a, c, b)` is orthonormal. -/
private theorem frame_orthonormal {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (b : Sph 3)
    (v : Sph 2) :
    let a := frameVector frame b v
    let c := cr b a
    ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ inner ℝ a c = 0 ∧ inner ℝ a (b : Amb 3) = 0 ∧
      inner ℝ c (b : Amb 3) = 0 := by
  intro a c
  set e : Amb 3 := (frame b : Amb 3)
  have he : ‖e‖ = 1 := norm_spin _
  have hb : ‖(b : Amb 3)‖ = 1 := norm_spin _
  have heb : inner ℝ e (b : Amb 3) = 0 := hf.2 b
  have hbe : inner ℝ (b : Amb 3) e = 0 := by rw [real_inner_comm, heb]
  have hv : v.val 0 ^ 2 + v.val 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq v.val
    rw [norm_spin, Fin.sum_univ_two, one_pow] at h
    exact h.symm
  have hf' : ‖cr (b : Amb 3) e‖ = 1 := by
    have h : ‖cr (b : Amb 3) e‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_cr_cr, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hb, he, hbe, heb]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have ha' : a = v.val 0 • e + v.val 1 • cr (b : Amb 3) e := rfl
  have hab : inner ℝ a (b : Amb 3) = 0 := by
    rw [ha', inner_add_left, real_inner_smul_left, real_inner_smul_left, heb,
      real_inner_comm, inner_left_cr]
    ring
  have ha : ‖a‖ = 1 := by
    have h : ‖a‖ ^ 2 = 1 := by
      rw [ha', norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        inner_right_cr, norm_smul, norm_smul, he, hf', mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      linear_combination hv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hc : ‖c‖ = 1 := by
    have h : ‖c‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_cr_cr, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hb, ha, real_inner_comm a (b : Amb 3), hab]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  refine ⟨ha, hc, inner_right_cr _ _, hab, ?_⟩
  rw [real_inner_comm, inner_left_cr]

/-- Away from the centre the inserted profile is a unit vector with third coordinate `> -1`. -/
private theorem profile_unit (ψ : ℝ → ℝ) (radius t : ℝ) (A : E2 ≃L[ℝ] E2) {z : E2}
    (hz : A z ≠ 0) :
    let w := insertionProfile ψ radius t A z
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 ∧ -1 < w 2 := by
  intro w
  have hu : 0 < ‖A z‖ ^ 2 := by positivity
  set a := t * ψ (‖z‖ / radius)
  set d := ‖A z‖ ^ 2 + a ^ 2 with hd_def
  have hd : 0 < d := by positivity
  have h0 : w 0 = 2 * a * A z 0 / d := rfl
  have h1 : w 1 = -2 * a * A z 1 / d := rfl
  have h2 : w 2 = (‖A z‖ ^ 2 - a ^ 2) / d := rfl
  have hn : ‖A z‖ ^ 2 = A z 0 ^ 2 + A z 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  constructor
  · rw [h0, h1, h2]
    field_simp
    rw [hd_def, hn]
    ring
  · rw [h2, lt_div_iff₀ hd]
    linarith

private theorem faceOffset_ne_zero {R : ℕ} (p x : Site R R) : faceOffset p x ≠ 0 := by
  intro h
  have h0 : ((x.1 - p.1).valMinAbs : ℝ) + 1 / 2 = 0 :=
    congrArg (fun z : E2 => z 0) h
  have h1 : (2 * (x.1 - p.1).valMinAbs + 1 : ℤ) = 0 := by
    have h2 : (2 : ℝ) * ((x.1 - p.1).valMinAbs : ℝ) + 1 = 0 := by linarith
    exact_mod_cast h2
  omega

/-- The profile read in the frame is a unit vector which is never opposite to the base. -/
private theorem profileAt_unit {ψ : ℝ → ℝ} {radius t : ℝ} {frame : Sph 3 → Sph 3}
    (hf : Del.IsFrame frame) (b : Sph 3) (v : Sph 2) (sign : Fin 2) {z : E2} (hz : z ≠ 0) :
    let w := profileAt ψ radius t frame b v sign z
    ‖w‖ = 1 ∧ -1 < inner ℝ (b : Amb 3) w := by
  intro w
  obtain ⟨ha, hc, hac, hab, hcb⟩ := frame_orthonormal hf b v
  obtain ⟨hsum, hlt⟩ := profile_unit ψ radius t (ContinuousLinearEquiv.refl ℝ E2) (z := z) hz
  set u := insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z
  obtain ⟨hn, hi⟩ := norm_sq_triple ha hc (norm_spin b) hac hab hcb (u 0)
    ((if sign = 0 then 1 else -1) * u 1) (u 2)
  have hw : w = u 0 • frameVector frame b v +
      ((if sign = 0 then 1 else -1) * u 1) • cr b (frameVector frame b v) +
      u 2 • (b : Amb 3) := rfl
  rw [← hw] at hn hi
  refine ⟨?_, hi ▸ hlt⟩
  have hs : ((if sign = 0 then 1 else -1) * u 1) ^ 2 = u 1 ^ 2 := by
    split <;> ring
  rw [hs, hsum] at hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hn

/-- Beyond twice the cutoff radius the profile is the base spin. -/
private theorem profileAt_far {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {radius t : ℝ}
    (hr : 0 < radius) (frame : Sph 3 → Sph 3) (b : Sph 3) (v : Sph 2) (sign : Fin 2) {z : E2}
    (hz : 2 * radius ≤ ‖z‖) :
    profileAt ψ radius t frame b v sign z = (b : Amb 3) := by
  have h0 : ψ (‖z‖ / radius) = 0 := hψ.2.2.2 _ ((le_div_iff₀ hr).mpr hz)
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have hw : insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z =
      WithLp.toLp 2 ![0, 0, 1] := by
    simp [insertionProfile, h0, hn]
  simp [profileAt, hw]

/-- The rotation from the base to the profile preserves norms. -/
private theorem rotation_norm {ψ : ℝ → ℝ} {radius t : ℝ} {frame : Sph 3 → Sph 3}
    (hf : Del.IsFrame frame) (b : Sph 3) (v : Sph 2) (sign : Fin 2) {z : E2} (hz : z ≠ 0)
    (y : Amb 3) :
    ‖shortestRotation (b : Amb 3) (profileAt ψ radius t frame b v sign z) y‖ = ‖y‖ := by
  obtain ⟨hn, hi⟩ := profileAt_unit (ψ := ψ) (radius := radius) (t := t) hf b v sign hz
  let w : Sph 3 := ⟨profileAt ψ radius t frame b v sign z, by simpa using hn⟩
  exact (ShortestRotation.proof 3 b w hi).1 y

/-- The spin after the insertion is the rotated spin; the fallback branch is never taken. -/
private theorem insertionMap_coe {R : ℕ} [NeZero R] {ψ : ℝ → ℝ} {radius t : ℝ}
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (p base : Site R R) (v : Sph 2)
    (sign : Fin 2) (q : Spins R 3) (x : Site R R) :
    (insertionMap ψ radius t frame p base v sign q x : Amb 3) =
      shortestRotation (q base : Amb 3)
        (profileAt ψ radius t frame (q base) v sign (faceOffset p x)) (q x : Amb 3) := by
  have hn := (rotation_norm (ψ := ψ) (radius := radius) (t := t) hf (q base) v sign
    (faceOffset_ne_zero p x) (q x : Amb 3)).trans (norm_spin (q x))
  have h0 : shortestRotation (q base : Amb 3)
      (profileAt ψ radius t frame (q base) v sign (faceOffset p x)) (q x : Amb 3) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  simp [insertionMap, h0, unitSpin, hat, hn]

private theorem insertionMap_far {R : ℕ} [NeZero R] {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {radius t : ℝ} (hr : 0 < radius) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (p base : Site R R) (v : Sph 2) (sign : Fin 2) (q : Spins R 3) (x : Site R R)
    (hx : 2 * radius ≤ ‖faceOffset p x‖) :
    insertionMap ψ radius t frame p base v sign q x = q x := by
  apply Subtype.ext
  rw [insertionMap_coe hf, profileAt_far hψ hr frame _ _ _ hx, Shortest.rotation_self,
    ContinuousLinearMap.id_apply]

/-- The rotation at one site, with the base spin given, preserves the area of the sphere. -/
private theorem site_measurePreserving {ψ : ℝ → ℝ} {radius t : ℝ} {frame : Sph 3 → Sph 3}
    (hf : Del.IsFrame frame) (b : Sph 3) (v : Sph 2) (sign : Fin 2) {z : E2} (hz : z ≠ 0)
    {g : Sph 3 → Sph 3}
    (hg : ∀ y, (g y : Amb 3) = shortestRotation (b : Amb 3)
      (profileAt ψ radius t frame b v sign z) (y : Amb 3)) :
    MeasurePreserving g (sphUnif 3) (sphUnif 3) := by
  let L : Amb 3 →ₗᵢ[ℝ] Amb 3 :=
    ⟨(shortestRotation (b : Amb 3) (profileAt ψ radius t frame b v sign z)).toLinearMap,
      rotation_norm hf b v sign hz⟩
  have h : g = rotSpin (L.toLinearIsometryEquiv rfl) :=
    funext fun y => Subtype.ext (hg y)
  exact h ▸ SphereUniform.proof 3 _

/-- Joint measurability of the rotated spin in the base spin, the phase and the spin. -/
private theorem measurable_rotated {α : Type*} [MeasurableSpace α] (ψ : ℝ → ℝ) (radius t : ℝ)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (sign : Fin 2) (z : E2)
    {b : α → Sph 3} {v : α → Sph 2} {y : α → Amb 3} (hb : Measurable b) (hv : Measurable v)
    (hy : Measurable y) :
    Measurable fun s => shortestRotation (b s : Amb 3)
      (profileAt ψ radius t frame (b s) (v s) sign z) (y s) := by
  have hb' : Measurable fun s => (b s : Amb 3) := measurable_subtype_coe.comp hb
  have he : Measurable fun s => (frame (b s) : Amb 3) :=
    measurable_subtype_coe.comp (hf.1.comp hb)
  have hcr {f g : α → Amb 3} (hf : Measurable f) (hg : Measurable g) :
      Measurable fun s => cr (f s) (g s) :=
    continuous_cr.measurable.comp (hf.prodMk hg)
  have hvi (i : Fin 2) : Measurable fun s => (v s).val i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (measurable_subtype_coe.comp hv)
  have ha : Measurable fun s => frameVector frame (b s) (v s) :=
    ((hvi 0).smul he).add ((hvi 1).smul (hcr hb' he))
  set u := insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z
  have hw : Measurable fun s => profileAt ψ radius t frame (b s) (v s) sign z :=
    ((ha.const_smul (u 0)).add
      ((hcr hb' ha).const_smul ((if sign = 0 then 1 else -1) * u 1))).add (hb'.const_smul (u 2))
  have hs := hb'.add hw
  have hin {f g : α → Amb 3} (hf : Measurable f) (hg : Measurable g) :
      Measurable fun s => inner ℝ (f s) (g s) :=
    continuous_inner.measurable.comp (hf.prodMk hg)
  simp only [rotation_apply]
  exact (hy.sub
    ((((hin hb' hw).const_add 1).inv.mul (hin hs hy)).smul hs)).add
    (((hin hb' hy).const_mul 2).smul hw)

private theorem measurable_spin {α : Type*} [MeasurableSpace α] {f : α → Sph 3}
    (h : Measurable fun a => (f a : Amb 3)) : Measurable f :=
  h.subtype_mk

/-- The new spin at one site is jointly measurable in the configuration and the phase. -/
private theorem measurable_site {R : ℕ} [NeZero R] (ψ : ℝ → ℝ) (radius t : ℝ)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (p base : Site R R) (sign : Fin 2)
    (x : Site R R) :
    Measurable fun s : Spins R 3 × Sph 2 =>
      insertionMap ψ radius t frame p base s.2 sign s.1 x := by
  have hb : Measurable fun s : Spins R 3 × Sph 2 => s.1 base :=
    (measurable_pi_apply base).comp measurable_fst
  have hv : Measurable fun s : Spins R 3 × Sph 2 => s.2 := measurable_snd
  have hy : Measurable fun s : Spins R 3 × Sph 2 => (s.1 x : Amb 3) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_fst)
  have hm := measurable_rotated ψ radius t hf sign (faceOffset p x) hb hv hy
  refine measurable_spin ?_
  simp only [insertionMap_coe hf]
  exact hm

/-- Joint measurability with a countable last variable. -/
private theorem measurable_triple {A B C E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] [Countable C] [MeasurableSingletonClass C]
    {F : A → B → C → E} (h : ∀ c, Measurable fun s : A × B => F s.1 s.2 c) :
    Measurable fun z : A × B × C => F z.1 z.2.1 z.2.2 := by
  have h' : Measurable fun s : (A × B) × C => F s.1.1 s.1.2 s.2 :=
    measurable_from_prod_countable_left h
  exact h'.comp MeasurableEquiv.prodAssoc.symm.measurable

private theorem insertionMap_measurable {R : ℕ} [NeZero R] (ψ : ℝ → ℝ) (radius t : ℝ)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (p base : Site R R) :
    Measurable fun z : Spins R 3 × Sph 2 × Fin 2 =>
      insertionMap ψ radius t frame p base z.2.1 z.2.2 z.1 := by
  exact measurable_triple
    (F := fun (q : Spins R 3) (v : Sph 2) (sign : Fin 2) =>
      insertionMap ψ radius t frame p base v sign q)
    fun sign => Measurable.of_eval fun x => measurable_site ψ radius t hf p base sign x

/-- Product area is preserved when the base lies outside the support of the profile. -/
private theorem insertionMap_preserving {R : ℕ} [NeZero R] {ψ : ℝ → ℝ}
    (hψ : InsertionCutoff ψ) {radius t : ℝ} (hr : 0 < radius) {frame : Sph 3 → Sph 3}
    (hf : Del.IsFrame frame) (p base : Site R R) (hbase : 2 * radius ≤ ‖faceOffset p base‖)
    (v : Sph 2) (sign : Fin 2) :
    MeasurePreserving (insertionMap ψ radius t frame p base v sign)
      (productUnif (Site R R) 3) (productUnif (Site R R) 3) := by
  have : IsProbabilityMeasure (sphUnif 3) := isProbabilityMeasure_sphUnif (by norm_num)
  -- The rotation at the site `x` given the base spin `b`.
  let g (x : Site R R) (b y : Sph 3) : Sph 3 :=
    insertionMap ψ radius t frame p base v sign
      (Function.update (fun _ => b) x y) x
  have hg (x : Site R R) (hx : x ≠ base) (b y : Sph 3) :
      (g x b y : Amb 3) = shortestRotation (b : Amb 3)
        (profileAt ψ radius t frame b v sign (faceOffset p x)) (y : Amb 3) := by
    simp only [g, insertionMap_coe hf, Function.update_self,
      Function.update_of_ne (Ne.symm hx)]
  refine measurePreserving_pi_of_fixed_coordinate (fun _ => sphUnif 3) base g
    (fun x => ?_) (fun x hx b => ?_) _ (fun q => ?_) (fun q x hx => ?_)
  · have hu : Measurable fun z : Sph 3 × Sph 3 =>
        Function.update (fun _ : Site R R => z.1) x z.2 := by
      refine Measurable.of_eval fun x' => ?_
      by_cases h : x' = x
      · subst h
        simpa only [Function.update_self] using measurable_snd
      · simpa only [Function.update_of_ne h] using measurable_fst
    exact (measurable_pi_apply x).comp ((insertionMap_measurable ψ radius t hf p base).comp
      (hu.prodMk (measurable_const (a := (v, sign)))))
  · exact site_measurePreserving hf b v sign (faceOffset_ne_zero p x) (hg x hx b)
  · exact insertionMap_far hψ hr hf p base v sign q base hbase
  · apply Subtype.ext
    rw [insertionMap_coe hf, hg x hx]

/-- The base site of a face lies at distance between `3Ds` and `4Ds`. -/
private theorem baseSites {R : ℕ} [NeZero R] {D s : ℝ} (hDs : 4 ≤ D * s)
    (hR : 100000 * (D * s + 1) < (R : ℝ)) : BaseSites D s (baseSite (R := R) D s) := by
  intro p
  set m := Nat.ceil (7 * D * s / 2) with hm
  have h7 : (0 : ℝ) ≤ 7 * D * s / 2 := by linarith
  have hlo : 7 * D * s / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hhi : (m : ℝ) < 7 * D * s / 2 + 1 := Nat.ceil_lt_add_one h7
  have hmR : m * 2 ≤ R := by
    have h : (m : ℝ) * 2 ≤ R := by linarith
    exact_mod_cast h
  have h1 : (baseSite D s p).1 - p.1 = (m : ZMod R) := by
    simp [baseSite, ← hm]
  have h2 : (baseSite D s p).2 - p.2 = 0 := by
    simp [baseSite]
  have hf : faceOffset p (baseSite D s p) = WithLp.toLp 2 ![(m : ℝ) + 1 / 2, 1 / 2] := by
    simp [faceOffset, faceSite, h1, h2, ZMod.valMinAbs_natCast_of_le_half
      (show m ≤ R / 2 by omega)]
  have hsq : ‖faceOffset p (baseSite D s p)‖ ^ 2 = ((m : ℝ) + 1 / 2) ^ 2 + (1 / 2) ^ 2 := by
    rw [hf, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hN := norm_nonneg (faceOffset p (baseSite D s p))
  constructor
  · nlinarith
  · have h : ‖faceOffset p (baseSite D s p)‖ ≤ (m : ℝ) + 1 := by nlinarith
    linarith

end DelInsertionGeometry

open DelInsertionGeometry in
theorem DelInsertionGeometry.proof : DelInsertionGeometry.Stmt := by
  intro ψ hψ frame hf D s _ _ hDs R hR _
  have hb := baseSites (R := R) hDs hR
  refine ⟨hb, fun t _ _ p => ?_⟩
  have hr : 0 < D * s := by linarith
  refine ⟨insertionMap_measurable ψ (D * s) t hf p (baseSite D s p), fun v sign q x hx => ?_,
    fun v sign => ?_⟩
  · exact insertionMap_far hψ hr hf p _ v sign q x (by linarith)
  · exact (insertionMap_preserving hψ hr hf p _ (by linarith [(hb p).1]) v sign).map_eq

end SigmaModel
