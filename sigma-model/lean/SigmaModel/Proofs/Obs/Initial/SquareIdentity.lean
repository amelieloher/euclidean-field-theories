module

public import SigmaModel.Proofs.Obs.Initial.SquareSymmetries

/-!
# InitialPrefix (paper L1096–L1103)

Square-torus component weights and their bounds.
Adapted from an earlier version in this project.
-/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace SigmaModel.InitialSquare

variable {n l : ℕ}

/-! ### Agreement of the torus with the plane -/

/-- the region in which the projection is injective -/
def Reg (c : Site 0 0) (r : ℤ) (x : Site 0 0) : Prop :=
  4 * |coordInt x.1 - coordInt c.1| ≤ r ∧ 4 * |coordInt x.2 - coordInt c.2| ≤ r

theorem reg_inj {w : ℕ} {c : Site 0 0} {r : ℤ} (hr : r < 2 * w) {x y : Site 0 0} (hx : Reg c r x)
  (hy : Reg c r y)
    (h : toTorus w x = toTorus w y) : x = y := by
  have key : ∀ a b z : ℤ, ((a : ZMod w)) = b → 4 * |a - z| ≤ r → 4 * |b - z| ≤ r → a = b := by
    intro a b z hab h1 h2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have h3 : |b - a| < w := by
      have := abs_sub_le b z a
      rw [abs_sub_comm z a] at this
      omega
    have := Int.eq_zero_of_abs_lt_dvd hab h3
    omega
  exact Prod.ext (key _ _ _ (congrArg Prod.fst h) hx.1 hy.1) (key _ _ _ (congrArg Prod.snd h) hx.2
    hy.2)

theorem Reg.mono {c : Site 0 0} {r r' : ℤ} (h : r ≤ r') {x : Site 0 0} (hx : Reg c r x) : Reg c r' x
  :=
  ⟨hx.1.trans h, hx.2.trans h⟩

theorem reg_box {M : ℕ} {c x y : Site 0 0} {r : ℤ} (hx : Reg c r x) (hy : y ∈ box M x) : Reg c (r +
  4 * M) y := by
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp hy
  have e1 : coordInt (x + vec 0 a b).1 = coordInt x.1 + a := rfl
  have e2 : coordInt (x + vec 0 a b).2 = coordInt x.2 + b := rfl
  constructor
  · have := abs_add_le (coordInt x.1 - coordInt c.1) a
    have := hx.1
    rw [e1, show coordInt x.1 + a - coordInt c.1 = coordInt x.1 - coordInt c.1 + a by ring]
    omega
  · have := abs_add_le (coordInt x.2 - coordInt c.2) b
    have := hx.2
    rw [e2, show coordInt x.2 + b - coordInt c.2 = coordInt x.2 - coordInt c.2 + b by ring]
    omega

theorem reg_small {w : ℕ} {P : Finset (Site 0 0)} (h : IsSmall w P) : ∃ c, ∀ x ∈ P, Reg c w x := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun x hx => ?_⟩
  have h1 := hc x hx
  have key : ∀ A B : ℤ, 16 * (A ^ 2 + B ^ 2) ≤ (w : ℤ) ^ 2 → 4 * |A| ≤ w := fun A B h => by
    have h2 : (4 * |A|) ^ 2 ≤ (w : ℤ) ^ 2 := by rw [mul_pow, sq_abs]; nlinarith [sq_nonneg B]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp h2
  exact ⟨key _ _ h1, key _ _ (by rwa [add_comm])⟩

theorem norm_diff_le (q : Config (Site l l) n) (e : Bond l) : ‖bondDiff q e‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]; norm_num

/-- a bond which switches off a square is close to it -/
theorem dist_of_off {R u : ℝ} (hR : 0 < R) (hu : 0 < u) {M : ℕ} (hlog : R * Real.log (2 / u) + 2 ≤
  M) {d r : ℝ}
    (hr : r ≤ 2) (h : u * Real.exp (d / R) < r) : d + 2 ≤ M := by
  have h1 : Real.exp (d / R) < 2 / u := by rw [lt_div_iff₀ hu]; nlinarith
  have h2 : d / R < Real.log (2 / u) := by rwa [Real.lt_log_iff_exp_lt (by positivity)]
  rw [div_lt_iff₀ hR] at h2
  nlinarith

theorem coord_dist (e f : Bond 0) : |((coordInt e.1.1 - coordInt f.1.1 : ℤ) : ℝ)| ≤ bondDist e f + 1
  / 2 ∧
    |((coordInt e.1.2 - coordInt f.1.2 : ℤ) : ℝ)| ≤ bondDist e f + 1 / 2 := by
  have key : ∀ (a s : ℝ), |s| ≤ 1 / 2 → |a| ≤ |a + s| + 1 / 2 := by
    intro a s hs
    have := abs_sub_abs_le_abs_sub a (a + s)
    have h2 : |a - (a + s)| = |s| := by rw [← abs_neg]; congr 1; ring
    linarith
  have hh : ∀ i j : Fin 2, ∀ k : Fin 2, |((if i = k then (1 : ℝ) else 0) - if j = k then 1 else 0) /
    2| ≤ 1 / 2 := by
    intro i j k
    split_ifs <;> norm_num
  unfold bondDist
  constructor
  · refine (key _ _ (hh e.2 f.2 0)).trans ?_
    linarith [abs_nonneg (((coordInt e.1.2 - coordInt f.1.2 : ℤ) : ℝ) + ((if e.2 = 1 then 1 else 0)
      - if f.2 = 1 then 1 else 0) / 2)]
  · refine (key _ _ (hh e.2 f.2 1)).trans ?_
    linarith [abs_nonneg (((coordInt e.1.1 - coordInt f.1.1 : ℤ) : ℝ) + ((if e.2 = 0 then 1 else 0)
      - if f.2 = 0 then 1 else 0) / 2)]

/-- the near bond in boxes -/
theorem mem_box_of_dist {e f : Bond 0} {M : ℕ} (h : bondDist e f + 2 ≤ M) : e.1 ∈ box (M - 1) f.1 ∧
  f.1 ∈ box (M - 1) e.1 := by
  have h1 := coord_dist e f
  have hM : 1 ≤ M := by
    have : 0 ≤ bondDist e f := by unfold bondDist; positivity
    exact_mod_cast (by linarith : (1 : ℝ) ≤ M)
  have h2 : |coordInt e.1.1 - coordInt f.1.1| ≤ ((M - 1 : ℕ) : ℤ) := by
    have : |((coordInt e.1.1 - coordInt f.1.1 : ℤ) : ℝ)| ≤ ((M - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hM, Nat.cast_one]; linarith [h1.1]
    exact_mod_cast this
  have h3 : |coordInt e.1.2 - coordInt f.1.2| ≤ ((M - 1 : ℕ) : ℤ) := by
    have : |((coordInt e.1.2 - coordInt f.1.2 : ℤ) : ℝ)| ≤ ((M - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hM, Nat.cast_one]; linarith [h1.2]
    exact_mod_cast this
  have : e.1 ∈ box (M - 1) f.1 := by
    refine mem_box.mpr ⟨_, _, h2, h3, ?_⟩
    have : ∀ a b : ZMod 0, a = b + Int.cast (coordInt a - coordInt b) := by
      intro a b
      have hc : ∀ a : ZMod 0, (Int.cast (coordInt a) : ZMod 0) = a := fun a => rfl
      rw [Int.cast_sub, hc, hc]; ring
    exact Prod.ext (this _ _) (this _ _)
  exact ⟨this, box_symm this⟩

theorem bondDist_shift (x t y : Site 0 0) (i j : Fin 2) : bondDist (x + t, i) (y, j) = bondDist (x,
  i) (y - t, j) := by
  have ha : ∀ a b c : ZMod 0, coordInt (a + b) - coordInt c = coordInt a - coordInt (c - b) := by
    intro a b c
    change (a : ℤ) + b - c = a - (c - b)
    ring
  simp only [bondDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, ha]

theorem toTorus_sub (x y : Site 0 0) : toTorus l (x - y) = toTorus l x - toTorus l y := by
  rw [eq_sub_iff_add_eq, ← toTorus_add, sub_add_cancel]

/-- **The torus weights agree with the plane weights** on all small supports. -/
theorem weight_agree (G : StepGeometry) (hR : 0 < G.rStar) {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hlog : G.rStar * Real.log (2 / u) + 2 ≤ M) {w : ℕ} (hw : 4 * M + 4 < w) (β : ℝ) {P : Finset
      (Site 0 0)}
    {X : Finset (Bond 0)} (hP : IsSmall w P) (hX : bondSites X ⊆ P) (q : Config (Site w w) n) :
    weight G M β u (P.image (toTorus w)) (X.image (tb w)) q = weight G M β u P X (unfold q) := by
  obtain ⟨c, hc⟩ := reg_small hP
  set r : ℤ := w + 4 * M + 4 with hr
  have hrw : r < 2 * w := by omega
  have hXP : X ⊆ innerBonds P := fun e he => mem_innerBonds.mpr
    ⟨hX (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)), hX (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ he))⟩
  have rP : ∀ x ∈ P, Reg c r x := fun x hx => (hc x hx).mono (by omega)
  have rB : ∀ x ∈ ballUnion M X, Reg c r x := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_ballUnion.mp hx
    have h1 := mem_innerBonds.mp (hXP he)
    rcases Finset.mem_union.mp hxe with h | h
    · exact (reg_box (hc _ h1.1) h).mono (by omega)
    · exact (reg_box (hc _ h1.2) h).mono (by omega)
  have tinj : Set.InjOn (tb w) (innerBonds P : Finset (Bond 0)) := by
    intro a ha b hb h
    have h1 := reg_inj hrw (rP _ (mem_innerBonds.mp ha).1) (rP _ (mem_innerBonds.mp hb).1) (congrArg
      Prod.fst h)
    exact Prod.ext h1 (congrArg (fun z : Bond w => z.2) h)
  refine weight_map G β u ?_ (by rwa [Finset.union_eq_right.mpr hXP]) (fun e => image_near M e) ?_
    (fun e => ?_) fun hPB e he => ?_
  · intro x hx y hy h
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    exact reg_inj hrw (hx.elim (rP x) (rB x)) (hy.elim (rP y) (rB y)) h
  · ext e
    simp only [mem_innerBonds, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, hxe⟩, ⟨z, hz, hze⟩⟩
      have h1 : tb w (x, e.2) = e := Prod.ext hxe rfl
      have h2 : toTorus w (Bond.tip (l := 0) (x, e.2)) = toTorus w z := by rw [← tb_tip, h1, hze]
      have h3 : Reg c r (Bond.tip (l := 0) (x, e.2)) :=
        (reg_box (hc x hx) (tip_mem_box (l := 0) (x, e.2))).mono (by push_cast; omega)
      have h4 := reg_inj hrw h3 (rP z hz) h2
      exact ⟨(x, e.2), ⟨hx, h4 ▸ hz⟩, h1⟩
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, (tb_tip a).symm⟩⟩
  · rw [unfold_diff]
  · set t := liftSite (toTorus w e.1) - e.1 with ht
    have ht0 : toTorus w t = 0 := by rw [ht, toTorus_sub, toTorus_liftSite, sub_self]
    have hlift : liftSite (tb w e).1 = e.1 + t := by rw [ht]; simp [tb]
    have hlift0 : ((liftSite e.1, e.2) : Bond 0) = e := by rw [liftSite_zero]
    unfold Off
    rw [hlift, hlift0]
    constructor
    · rintro ⟨f, hf, hlt⟩
      obtain ⟨f0, hf0, hff⟩ := Finset.mem_image.mp hf
      have hd : bondDist (e.1 + t, (tb w e).2) f = bondDist e (f.1 - t, f.2) := bondDist_shift _ _ _
        _ _
      have h1 := dist_of_off hR hu hlog (norm_diff_le _ _) hlt
      rw [hd] at h1 hlt
      have h2 := (mem_box_of_dist h1).2
      have h3 : Reg c r (f.1 - t) := (reg_box (hc _ (mem_innerBonds.mp he).1) h2).mono (by omega)
      have h4 : f0.1 = f.1 - t := by
        refine reg_inj hrw (rP _ (mem_innerBonds.mp (hXP hf0)).1) h3 ?_
        rw [toTorus_sub, ht0, sub_zero]; exact congrArg Prod.fst hff
      have h5 : f0 = (f.1 - t, f.2) := Prod.ext h4 (congrArg (fun z : Bond w => z.2) hff)
      refine ⟨f0, hf0, ?_⟩
      rw [← h5] at hlt
      rwa [unfold_diff, tb_zero, unfold_diff, hff, ← unfold_diff]
    · rintro ⟨f, hf, hlt⟩
      rw [tb_zero] at hf
      have h1 : tb w (f.1 + t, f.2) = tb w f := Prod.ext (by simp [tb, toTorus_add, ht0]) rfl
      refine ⟨(f.1 + t, f.2), by rw [h1]; exact Finset.mem_image_of_mem _ hf, ?_⟩
      have hd : bondDist (e.1 + t, (tb w e).2) (f.1 + t, f.2) = bondDist e f :=
        (bondDist_shift _ _ _ _ _).trans (by rw [add_sub_cancel_right]; rfl)
      rw [hd, unfold_diff, h1]
      rwa [unfold_diff, tb_zero, unfold_diff] at hlt

/-! ### The density identity -/

section identity
variable {w : ℕ}

/-- the class of `e` among the long bonds -/
noncomputable def cls (M : ℕ) (D : Finset (Bond w)) (e : Bond w) : Finset (Bond w) :=
  D.filter fun f => Relation.ReflTransGen (Touch M D) e f

theorem mem_cls {M : ℕ} {D : Finset (Bond w)} {e f : Bond w} :
    f ∈ cls M D e ↔ f ∈ D ∧ Relation.ReflTransGen (Touch M D) e f := by simp [cls]

theorem rtg_symm {M : ℕ} {D : Finset (Bond w)} {e f : Bond w} (h : Relation.ReflTransGen (Touch M D)
  e f) :
    Relation.ReflTransGen (Touch M D) f e := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head h.symm

theorem cls_eq {M : ℕ} {D : Finset (Bond w)} {e f : Bond w} (h : Relation.ReflTransGen (Touch M D) e
  f) :
    cls M D e = cls M D f := by
  ext g
  rw [mem_cls, mem_cls]
  exact and_congr_right fun _ => ⟨fun h' => (rtg_symm h).trans h', fun h' => h.trans h'⟩

theorem cls_linked {M : ℕ} {D : Finset (Bond w)} {e : Bond w} : Linked M (cls M D e) := by
  have key : ∀ f, Relation.ReflTransGen (Touch M D) e f → Relation.ReflTransGen (Touch M (cls M D
    e)) e f := by
    intro f hf
    induction hf with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ⟨mem_cls.mpr ⟨h2.1, h1⟩, mem_cls.mpr ⟨h2.2.1, h1.tail h2⟩,
      h2.2.2⟩
  intro a ha b hb
  exact (rtg_symm (key a (mem_cls.mp ha).2)).trans (key b (mem_cls.mp hb).2)

/-- the only cover which contributes -/
noncomputable def theCover (M : ℕ) (D : Finset (Bond w)) : Finset (Finset (Site w w) × Finset (Bond
  w)) :=
  D.image fun e => (ballUnion M (cls M D e), cls M D e)

theorem theCover_disjoint {M : ℕ} {D : Finset (Bond w)} {α β : Finset (Site w w) × Finset (Bond w)}
    (hα : α ∈ theCover M D) (hβ : β ∈ theCover M D) {x : Site w w} (h1 : x ∈ α.1) (h2 : x ∈ β.1) : α
      = β := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hα
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨a, ha, hxa⟩ := mem_ballUnion.mp h1
  obtain ⟨b, hb, hxb⟩ := mem_ballUnion.mp h2
  have hab : Touch M D a b := ⟨(mem_cls.mp ha).1, (mem_cls.mp hb).1, Finset.not_disjoint_iff.mpr ⟨x,
    hxa, hxb⟩⟩
  have : cls M D e = cls M D f :=
    cls_eq (((mem_cls.mp ha).2.tail hab).trans (rtg_symm (mem_cls.mp hb).2))
  simp only [this]

theorem theCover_biUnion (M : ℕ) (D : Finset (Bond w)) : (theCover M D).biUnion Prod.snd = D := by
  ext e
  simp only [Finset.mem_biUnion, theCover, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, h⟩; exact (mem_cls.mp h).1
  · intro he; exact ⟨_, ⟨e, he, rfl⟩, mem_cls.mpr ⟨he, .refl⟩⟩

theorem theCover_isCover (M : ℕ) (D : Finset (Bond w)) : IsCover D (theCover M D) := by
  refine ⟨fun α hα β hβ hne => ?_, fun α hα => ?_, theCover_biUnion M D⟩
  · rw [Function.onFun, Finset.disjoint_left]
    exact fun x h1 h2 => hne (theCover_disjoint hα hβ h1 h2)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hα
    exact ⟨e, mem_cls.mpr ⟨he, .refl⟩⟩

theorem theCover_shape {M : ℕ} {D : Finset (Bond w)} {α : Finset (Site w w) × Finset (Bond w)} (hα :
  α ∈ theCover M D) :
    Shape M α.1 α.2 := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hα
  exact ⟨⟨e, mem_cls.mpr ⟨he, .refl⟩⟩, rfl, cls_linked⟩

theorem cover_unique {M : ℕ} {D : Finset (Bond w)} {Γ : Finset (Finset (Site w w) × Finset (Bond
  w))}
    (h : IsCover D Γ) (hS : ∀ α ∈ Γ, Shape M α.1 α.2) : Γ = theCover M D := by
  obtain ⟨hd, -, hU⟩ := h
  have hsub : ∀ α ∈ Γ, α.2 ⊆ D := fun α hα e he => hU ▸ Finset.mem_biUnion.mpr ⟨α, hα, he⟩
  have hcls : ∀ α ∈ Γ, ∀ e ∈ α.2, α = (ballUnion M (cls M D e), cls M D e) := by
    intro α hα e he
    have h2 : α.2 = cls M D e := by
      ext f
      rw [mem_cls]
      constructor
      · intro hf
        refine ⟨hsub α hα hf, ((hS α hα).2.2 e he f hf).lift id fun a b hab => ?_⟩
        exact ⟨hsub α hα hab.1, hsub α hα hab.2.1, hab.2.2⟩
      · rintro ⟨-, hf⟩
        induction hf with
        | refl => exact he
        | @tail b c _ h ih =>
          obtain ⟨β, hβ, hc⟩ := Finset.mem_biUnion.mp (hU.symm ▸ h.2.1 : c ∈ Γ.biUnion Prod.snd)
          obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp h.2.2
          by_cases hαβ : α = β
          · exact hαβ ▸ hc
          · exfalso
            have g1 : x ∈ α.1 := by rw [(hS α hα).2.1]; exact mem_ballUnion.mpr ⟨b, ih, hx1⟩
            have g2 : x ∈ β.1 := by rw [(hS β hβ).2.1]; exact mem_ballUnion.mpr ⟨c, hc, hx2⟩
            exact Finset.disjoint_left.mp (hd hα hβ hαβ) g1 g2
    exact Prod.ext (by rw [(hS α hα).2.1, h2]) h2
  ext α
  constructor
  · intro hα
    obtain ⟨e, he⟩ := (hS α hα).1
    exact Finset.mem_image.mpr ⟨e, hsub α hα he, (hcls α hα e he).symm⟩
  · intro hα
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨β, hβ, heβ⟩ := Finset.mem_biUnion.mp (hU.symm ▸ he : e ∈ Γ.biUnion Prod.snd)
    exact hcls β hβ e heβ ▸ hβ

variable [NeZero w]

/-- the long bonds -/
noncomputable def longB (u : ℝ) (q : Config (Site w w) n) : Finset (Bond w) := Finset.univ.filter
  fun e => u < ‖bondDiff q e‖

theorem mem_longB {u : ℝ} {q : Config (Site w w) n} {e : Bond w} : e ∈ longB u q ↔ u < ‖bondDiff q
  e‖ := by simp [longB]

theorem coverSum_weight (G : StepGeometry) (hR : 0 < G.rStar) {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hlog : G.rStar * Real.log (2 / u) + 2 ≤ M) (β : ℝ) (q : Config (Site w w) n) :
    coverSum (weight G M β u) u q = Real.exp (-(β * (∑ e ∈ longB u q, (‖bondDiff q e‖ ^ 2 / 2 -
      G.dStar * u * ‖bondDiff q e‖) +
      ∑ e, if ‖bondDiff q e‖ ≤ u ∧ Off G.rStar u (longB u q) q e then (1 - G.c₀) * ‖bondDiff q e‖ ^
        2 / 2 else 0))) := by
  have h1 : coverSum (weight G M β u) u q = ∏ α ∈ theCover M (longB u q), weight G M β u α.1 α.2 q
    := by
    unfold coverSum
    refine Finset.sum_eq_single (theCover M (longB u q)) (fun Γ hΓ hne => ?_) fun h => ?_
    · by_contra h0
      refine hne (cover_unique (Finset.mem_filter.mp hΓ).2 fun α hα => ?_)
      have := Finset.prod_ne_zero_iff.mp h0 α hα
      unfold weight at this
      split_ifs at this with hS
      · exact hS.1
      · exact absurd rfl this
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, theCover_isCover M _⟩) h
  have h2 : ∀ α ∈ theCover M (longB u q), weight G M β u α.1 α.2 q = Real.exp (-(β * removed G M u
    α.2 q)) := by
    intro α hα
    unfold weight
    refine ite_eq_left ⟨theCover_shape hα, fun e he => mem_longB.mp ?_⟩
    rw [← theCover_biUnion M (longB u q)]
    exact Finset.mem_biUnion.mpr ⟨α, hα, he⟩
  rw [h1, Finset.prod_congr rfl h2, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 2
  simp only [removed, Finset.sum_add_distrib]
  congr 1
  · conv_rhs => rw [← theCover_biUnion M (longB u q)]
    refine (Finset.sum_biUnion fun α hα β hβ hne => ?_).symm
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    refine hne (theCover_disjoint hα hβ (x := e.1) ?_ ?_)
    · rw [(theCover_shape hα).2.1]; exact (mem_innerBonds.mp (sub_innerBonds _ h1)).1
    · rw [(theCover_shape hβ).2.1]; exact (mem_innerBonds.mp (sub_innerBonds _ h2)).1
  · have h3 : ∀ α ∈ theCover M (longB u q), (∑ e ∈ innerBonds (ballUnion M α.2),
        if ‖bondDiff q e‖ ≤ u ∧ Off G.rStar u α.2 q e then (1 - G.c₀) * ‖bondDiff q e‖ ^ 2 / 2 else
          0) =
        ∑ e, if e ∈ innerBonds α.1 ∧ ‖bondDiff q e‖ ≤ u ∧ Off G.rStar u α.2 q e then
          (1 - G.c₀) * ‖bondDiff q e‖ ^ 2 / 2 else 0 := by
      intro α hα
      rw [← (theCover_shape hα).2.1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈
        innerBonds α.1)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ innerBonds α.1)) fun e he =>
        ite_eq_right fun h => (Finset.mem_filter.mp he).2 h.1, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      exact Finset.sum_congr rfl fun e he => by simp only [he, true_and]
    rw [Finset.sum_congr rfl h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hoff : ‖bondDiff q e‖ ≤ u ∧ Off G.rStar u (longB u q) q e
    · rw [ite_eq_left hoff]
      obtain ⟨hs, f, hf, hlt⟩ := hoff
      have hd := dist_of_off hR hu hlog (norm_diff_le _ _) hlt
      have hbox := (mem_box_of_dist hd).1
      have hM : 1 ≤ M := by
        have : 0 ≤ bondDist (liftSite e.1, e.2) f := by unfold bondDist; positivity
        exact_mod_cast (by linarith : (1 : ℝ) ≤ M)
      have hbase : e.1 ∈ box (M - 1) (tb w f).1 := by
        rw [← toTorus_liftSite e.1, tb, ← image_box]; exact Finset.mem_image_of_mem _ hbox
      have htip : e.tip ∈ box M (tb w f).1 := by
        have := box_trans hbase (tip_mem_box e)
        rwa [Nat.sub_add_cancel hM] at this
      set α : Finset (Site w w) × Finset (Bond w) := (ballUnion M (cls M (longB u q) (tb w f)), cls
        M (longB u q) (tb w f)) with hα
      have hαm : α ∈ theCover M (longB u q) := Finset.mem_image_of_mem _ hf
      have hfα : tb w f ∈ α.2 := mem_cls.mpr ⟨hf, .refl⟩
      have heα : e ∈ innerBonds α.1 := mem_innerBonds.mpr
        ⟨mem_ballUnion.mpr ⟨_, hfα, Finset.mem_union_left _ (box_mono (Nat.sub_le _ _) _ hbase)⟩,
          mem_ballUnion.mpr ⟨_, hfα, Finset.mem_union_left _ htip⟩⟩
      rw [Finset.sum_eq_single α]
      · exact ite_eq_left ⟨heα, hs, f, hfα, hlt⟩
      · intro β hβ hne
        refine ite_eq_right fun h => hne ?_
        exact theCover_disjoint hβ hαm (mem_innerBonds.mp h.1).1 (mem_innerBonds.mp heα).1
      · exact fun h => absurd hαm h
    · rw [ite_eq_right hoff]
      refine Finset.sum_eq_zero fun α hα => ite_eq_right fun h => hoff ⟨h.2.1, ?_⟩
      obtain ⟨f, hf, hlt⟩ := h.2.2
      refine ⟨f, ?_, hlt⟩
      rw [← theCover_biUnion M (longB u q)]
      exact Finset.mem_biUnion.mpr ⟨α, hα, hf⟩

theorem polySum_zero (b u : ℝ) (q : Config (Site w w) n) : polySum (0 : PolyCoef) b u q = 0 := by
  simp [polySum]

/-- The identity of Definition 4.6 at level zero (L1085, L1096-L1103), for all spins. -/
theorem density_identity (G : StepGeometry) (hc : G.c₀ ≤ 1) (hR : 0 < G.rStar) {M : ℕ} {u : ℝ} (hu :
  0 < u)
    (hE : ∀ y μ ν, G.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - G.c₀) else 0)
    (hlog : G.rStar * Real.log (2 / u) + 2 ≤ M) (β : ℝ) (q : Config (Site w w) n) (K0 : CoverFamily
      n 0) :
    Real.exp (-torusEnergy β q) = densityForm G 0 β u 0 ⟨0, 0, K0⟩ 0 (weight G M β u) q := by
  have happ : ∀ (g : Bond 0 → Amb n) (e : Bond 0), G.apply 0 g e = √(1 - G.c₀) • g e := by
    intro g e
    unfold StepGeometry.apply
    rw [tsum_eq_single 0 (fun y hy => by simp [hE, hy])]
    simp [hE]
  have hdiff : ∀ e : Bond w, bondDiff (unfold q) ((liftSite e.1, e.2) : Bond 0) = bondDiff q e := by
    intro e; rw [unfold_diff]; congr 1; exact Prod.ext (toTorus_liftSite _) rfl
  have hT : torusEnergy β q = β * ∑ e : Bond w, ‖bondDiff q e‖ ^ 2 / 2 := by
    unfold torusEnergy energyOn
    simp only [bondsMeeting_univ]
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bondEnergy, norm_sub_rev]
    simp only [bondDiff, Bond.tip]; ring
  unfold densityForm
  rw [coverSum_weight G hR hu hlog, ← Real.exp_add]
  congr 1
  have hsm : (∑ o, ∑ P, ∑ X, if IsShort u X q then (0 : SmoothFamily n w) o P X q else 0) = 0 := by
    simp
  have hv : (BulkData.mk 0 0 K0).vol = 0 := rfl
  rw [hsm, polySum_zero, hT, hv]
  have hm : maskedEnergy G 0 u q + (∑ e ∈ longB u q, (‖bondDiff q e‖ ^ 2 / 2 - G.dStar * u *
    ‖bondDiff q e‖) +
      ∑ e, if ‖bondDiff q e‖ ≤ u ∧ Off G.rStar u (longB u q) q e then (1 - G.c₀) * ‖bondDiff q e‖ ^
        2 / 2 else 0) =
      ∑ e : Bond w, ‖bondDiff q e‖ ^ 2 / 2 := by
    unfold maskedEnergy
    rw [longB, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hmask : (∀ f : Bond 0, ‖bondDiff (unfold q) f‖ ≤ u * Real.exp (bondDist (liftSite e.1, e.2)
      f / G.rStar)) ↔
        ¬ Off G.rStar u (longB u q) q e := by
      unfold Off
      push Not
      refine forall_congr' fun f => ⟨fun h _ => h, fun h => ?_⟩
      by_cases hf : tb w f ∈ longB u q
      · exact h hf
      · rw [mem_longB, not_lt, ← unfold_diff] at hf
        refine hf.trans (le_mul_of_one_le_right hu.le (Real.one_le_exp ?_))
        exact div_nonneg (by unfold bondDist; positivity) hR.le
    have hself : u < ‖bondDiff q e‖ → Off G.rStar u (longB u q) q e := by
      intro h
      refine ⟨(liftSite e.1, e.2), ?_, ?_⟩
      · rw [mem_longB, ← unfold_diff, hdiff]; exact h
      · rw [hdiff]; simpa [bondDist] using h
    simp only [hmask]
    rw [happ, hdiff, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by
      linarith), surrogate]
    change _ + ((if u < _ then _ else _) + if _ ∧ Off G.rStar u (longB u q) q e then _ else _) = _
    rcases le_or_gt ‖bondDiff q e‖ u with h | h
    · by_cases ho : Off G.rStar u (longB u q) q e
      · simp [h, ho, not_lt.mpr h]; ring
      · simp [h, ho, not_lt.mpr h]; ring
    · simp [h, hself h, not_le.mpr h]
  rw [← hm]; ring

end identity


end SigmaModel.InitialSquare
