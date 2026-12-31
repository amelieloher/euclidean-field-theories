module

public import SigmaModel.Proofs.Obs.Initial.SquareWeights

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

/-! ### Transport of a weight along a map of the sites -/

theorem disjoint_image_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} {s t :
  Finset α}
    (h : Set.InjOn f (s ∪ t : Finset α)) : Disjoint (s.image f) (t.image f) ↔ Disjoint s t := by
  constructor
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    exact fun x hx hy => hd (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy)
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro y hy hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hz
    exact hd ha (h (by simp [hb]) (by simp [ha]) hab ▸ hb)

theorem linked_image {M : ℕ} {l : ℕ} {τ : Bond 0 → Bond l} {J : Finset (Bond 0)}
    (ht : ∀ a ∈ J, ∀ b ∈ J, (Disjoint (near M (τ a)) (near M (τ b)) ↔ Disjoint (near M a) (near M
      b))) :
    Linked M (J.image τ) ↔ Linked M J := by
  constructor
  · intro h
    have key : ∀ e ∈ J, ∀ y, Relation.ReflTransGen (Touch M (J.image τ)) (τ e) y →
        ∀ f ∈ J, τ f = y → Relation.ReflTransGen (Touch M J) e f := by
      intro e he y hy
      induction hy with
      | refl =>
        intro f hf hfe
        refine .single ⟨he, hf, fun hd => ?_⟩
        have := (ht e he f hf).mpr hd
        rw [hfe, disjoint_self] at this
        exact absurd (this ▸ base_mem_near M (τ e)) (Finset.notMem_empty _)
      | tail _ hyz ih =>
        intro f hf hfe
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hyz.1
        subst hfe
        exact (ih g hg rfl).tail ⟨hg, hf, fun hd => hyz.2.2 ((ht g hg f hf).mpr hd)⟩
    intro e he f hf
    exact key e he _ (h _ (Finset.mem_image_of_mem _ he) _ (Finset.mem_image_of_mem _ hf)) f hf rfl
  · intro h x hx y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
    exact (h e he f hf).lift τ fun a b hab => ⟨Finset.mem_image_of_mem _ hab.1,
      Finset.mem_image_of_mem _ hab.2.1,
      fun hd => hab.2.2 ((ht a hab.1 b hab.2.1).mp hd)⟩

theorem weight_map (G : StepGeometry) {M : ℕ} (β u : ℝ) {σ : Site 0 0 → Site l l} {τ : Bond 0 → Bond
  l}
    {P : Finset (Site 0 0)} {J : Finset (Bond 0)} {q : Config (Site l l) n} {q0 : Config (Site 0 0)
      n}
    (hinj : Set.InjOn σ (P ∪ ballUnion M J : Finset (Site 0 0)))
    (tinj : Set.InjOn τ (J ∪ innerBonds P : Finset (Bond 0)))
    (hnear : ∀ e, (near M e).image σ = near M (τ e))
    (hin : innerBonds (P.image σ) = (innerBonds P).image τ)
    (hdiff : ∀ e, ‖bondDiff q (τ e)‖ = ‖bondDiff q0 e‖)
    (hoff : P = ballUnion M J → ∀ e ∈ innerBonds P, (Off G.rStar u (J.image τ) q (τ e) ↔ Off G.rStar
      u J q0 e)) :
    weight G M β u (P.image σ) (J.image τ) q = weight G M β u P J q0 := by
  have hball : (ballUnion M J).image σ = ballUnion M (J.image τ) := by
    rw [ballUnion, Finset.biUnion_image, ballUnion, Finset.image_biUnion]
    exact Finset.biUnion_congr rfl fun e _ => hnear e
  have hP : P.image σ = ballUnion M (J.image τ) ↔ P = ballUnion M J := by
    rw [← hball]
    refine ⟨fun h => ?_, fun h => by rw [← h]⟩
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem σ hx)
      rwa [← hinj (by simp [hy]) (by simp [hx]) hxy]
    · intro hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem σ hx)
      rwa [← hinj (by simp [hy]) (by simp [hx]) hxy]
  have hlink : Linked M (J.image τ) ↔ Linked M J := by
    refine linked_image fun a ha b hb => ?_
    rw [← hnear, ← hnear]
    refine disjoint_image_of_injOn (hinj.mono ?_)
    intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_ballUnion] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inr ⟨a, ha, hx⟩
    · exact Or.inr ⟨b, hb, hx⟩
  have hshape : Shape M (P.image σ) (J.image τ) ↔ Shape M P J := by
    rw [Shape, Shape, Finset.image_nonempty, hP, hlink]
  have hlong : (∀ e ∈ J.image τ, u < ‖bondDiff q e‖) ↔ ∀ e ∈ J, u < ‖bondDiff q0 e‖ := by
    simp only [Finset.forall_mem_image, hdiff]
  unfold weight
  by_cases hS : Shape M P J
  · have hr : removed G M u (J.image τ) q = removed G M u J q0 := by
      unfold removed
      rw [← (hP.mpr hS.2.1), hin, ← hS.2.1]
      congr 1
      · rw [Finset.sum_image fun a ha b hb h => tinj (by simp_all) (by simp_all) h]
        exact Finset.sum_congr rfl fun e _ => by rw [hdiff]
      · rw [Finset.sum_image fun a ha b hb h => tinj (by simp_all) (by simp_all) h]
        exact Finset.sum_congr rfl fun e he => by rw [hdiff, hoff hS.2.1 e he]
    simp only [hshape, hlong, hr]
  · rw [ite_eq_right fun h => hS (hshape.mp h.1), ite_eq_right fun h => hS h.1]

/-! ### Symmetries of the plane -/

theorem liftSite_zero (x : Site 0 0) : liftSite x = x := toTorus_liftSite x

/-- a symmetry of sites and bonds -/
structure Sym (σ : Site 0 0 → Site 0 0) (τ : Bond 0 → Bond 0) : Prop where
  inj : Function.Injective σ
  tinj : Function.Injective τ
  tsurj : Function.Surjective τ
  box : ∀ M x, (box M x).image σ = box M (σ x)
  ends : ∀ e, ((τ e).1 = σ e.1 ∧ (τ e).tip = σ e.tip) ∨ ((τ e).1 = σ e.tip ∧ (τ e).tip = σ e.1)
  dist : ∀ e f, bondDist (τ e) (τ f) = bondDist e f

theorem Sym.diff {σ : Site 0 0 → Site 0 0} {τ : Bond 0 → Bond 0} (h : Sym σ τ) (q : Config (Site 0
  0) n) (e : Bond 0) :
    ‖bondDiff q (τ e)‖ = ‖bondDiff (fun x => q (σ x)) e‖ := by
  rcases h.ends e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [bondDiff, bondDiff, h1, h2]
  · rw [bondDiff, bondDiff, h1, h2, norm_sub_rev]

theorem weight_sym (G : StepGeometry) {M : ℕ} (β u : ℝ) {σ : Site 0 0 → Site 0 0} {τ : Bond 0 → Bond
  0} (h : Sym σ τ)
    (P : Finset (Site 0 0)) (J : Finset (Bond 0)) (q : Config (Site 0 0) n) :
    weight G M β u (P.image σ) (J.image τ) q = weight G M β u P J fun x => q (σ x) := by
  refine weight_map G β u h.inj.injOn h.tinj.injOn (fun e => ?_) ?_ (h.diff q) fun _ e _ => ?_
  · rw [near, near, Finset.image_union, h.box, h.box]
    rcases h.ends e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Finset.union_comm]
  · ext e
    obtain ⟨e, rfl⟩ := h.tsurj e
    rw [h.tinj.mem_finset_image, mem_innerBonds, mem_innerBonds]
    rcases h.ends e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, h.inj.mem_finset_image, h.inj.mem_finset_image]
    · rw [h1, h2, h.inj.mem_finset_image, h.inj.mem_finset_image, and_comm]
  · simp only [Off, liftSite_zero]
    constructor
    · rintro ⟨f, hf, hlt⟩
      obtain ⟨f, rfl⟩ := h.tsurj f
      refine ⟨f, by simpa [tb_zero, h.tinj.eq_iff] using hf, ?_⟩
      rw [unfold_diff, tb_zero, h.diff] at hlt
      rw [unfold_diff, tb_zero, ← h.dist e f]
      exact hlt
    · rintro ⟨f, hf, hlt⟩
      refine ⟨τ f, Finset.mem_image_of_mem _ hf, ?_⟩
      rw [unfold_diff, tb_zero, h.diff]
      rw [unfold_diff, tb_zero, ← h.dist e f] at hlt
      exact hlt

theorem box_translate (M : ℕ) (x a : Site l l) : (box M x).image (· + a) = box M (x + a) := by
  ext y
  simp only [Finset.mem_image, mem_box]
  constructor
  · rintro ⟨_, ⟨c, d, h1, h2, rfl⟩, rfl⟩; exact ⟨c, d, h1, h2, by abel⟩
  · rintro ⟨c, d, h1, h2, rfl⟩; exact ⟨_, ⟨c, d, h1, h2, rfl⟩, by abel⟩

theorem coord_sub (a b c : ZMod 0) : coordInt (a + c) - coordInt (b + c) = coordInt a - coordInt b
  := by
  have h : ∀ a b : ZMod 0, coordInt (a + b) = coordInt a + coordInt b := fun a b => rfl
  rw [h, h]; ring

theorem sym_translate (a : Site 0 0) : Sym (· + a) fun e => (e.1 + a, e.2) where
  inj := add_left_injective a
  tinj e f h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun z : Bond 0 => z.2) h
    exact Prod.ext (add_left_injective a h1) h2
  tsurj e := ⟨(e.1 - a, e.2), by simp⟩
  box M x := box_translate M x a
  ends e := Or.inl ⟨rfl, by simp only [Bond.tip]; abel⟩
  dist e f := by simp only [bondDist, Prod.fst_add, Prod.snd_add, coord_sub]

/-- the inverse square symmetry -/
def inv (g : Bool × Bool × Bool) : Bool × Bool × Bool := if g.1 then (true, g.2.2, g.2.1) else g

theorem inv_inv (g : Bool × Bool × Bool) : inv (inv g) = g := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

theorem sqMap_inv (g : Bool × Bool × Bool) (x : Site 0 0) : sqMap g (sqMap (inv g) x) = x := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [sqMap, inv]

theorem sqBond_inv (g : Bool × Bool × Bool) (e : Bond 0) : sqBond g (sqBond (inv g) e) = e := by
  obtain ⟨⟨a, b⟩, i⟩ := e
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> fin_cases i <;> simp [sqBond, sqMap, inv, Bond.tip, step]

theorem sqMap_add (g : Bool × Bool × Bool) (x y : Site 0 0) : sqMap g (x + y) = sqMap g x + sqMap g
  y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [sqMap, add_comm]

theorem sqMap_vec (g : Bool × Bool × Bool) (M : ℕ) (a b : ℤ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ∃ c d : ℤ, |c| ≤ M ∧ |d| ≤ M ∧ sqMap g (vec 0 a b) = vec 0 c d := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩
  · exact ⟨a, b, ha, hb, by simp [sqMap]⟩
  · exact ⟨a, -b, ha, by simpa, by simp [sqMap, vec]⟩
  · exact ⟨-a, b, by simpa, hb, by simp [sqMap, vec]⟩
  · exact ⟨-a, -b, by simpa, by simpa, by simp [sqMap, vec]⟩
  · exact ⟨b, a, hb, ha, by simp [sqMap, vec]⟩
  · exact ⟨b, -a, hb, by simpa, by simp [sqMap, vec]⟩
  · exact ⟨-b, a, by simpa, ha, by simp [sqMap, vec]⟩
  · exact ⟨-b, -a, by simpa, by simpa, by simp [sqMap, vec]⟩

/-- twice the midpoint of a bond -/
def mid (e : Bond 0) : ℤ × ℤ := (2 * coordInt e.1.1 + (if e.2 = 0 then 1 else 0), 2 * coordInt e.1.2
  + if e.2 = 1 then 1 else 0)

theorem bondDist_mid (e f : Bond 0) :
    bondDist e f = |(((mid e).1 - (mid f).1 : ℤ) : ℝ)| / 2 + |(((mid e).2 - (mid f).2 : ℤ) : ℝ)| / 2
      := by
  have h2 : (2 : ℝ) = |2| := by norm_num
  unfold bondDist mid
  congr 1
  · rw [h2, ← abs_div, ← h2]; push_cast; congr 1; ring
  · rw [h2, ← abs_div, ← h2]; push_cast; congr 1; ring

theorem mid_sq (g : Bool × Bool × Bool) (e : Bond 0) : mid (sqBond g e) =
    (let s := if g.1 then ((mid e).2, (mid e).1) else mid e
     (if g.2.1 then -s.1 else s.1, if g.2.2 then -s.2 else s.2)) := by
  have hn : ∀ a : ZMod 0, coordInt (-a) = -coordInt a := fun a => rfl
  have ha : ∀ a b : ZMod 0, coordInt (a + b) = coordInt a + coordInt b := fun a b => rfl
  have h1 : coordInt 1 = 1 := rfl
  obtain ⟨⟨a, b⟩, i⟩ := e
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> fin_cases i <;>
    simp [sqBond, sqMap, Bond.tip, step, mid, hn, ha, h1] <;> ring

theorem sym_square (g : Bool × Bool × Bool) : Sym (sqMap g) (sqBond g) where
  inj := Function.LeftInverse.injective (g := sqMap (inv g)) fun x => by
    have := sqMap_inv (inv g) x; rwa [inv_inv] at this
  tinj := Function.LeftInverse.injective (g := sqBond (inv g)) fun x => by
    have := sqBond_inv (inv g) x; rwa [inv_inv] at this
  tsurj e := ⟨_, sqBond_inv g e⟩
  box M x := by
    ext y
    simp only [Finset.mem_image, mem_box]
    constructor
    · rintro ⟨_, ⟨a, b, h1, h2, rfl⟩, rfl⟩
      obtain ⟨c, d, h3, h4, h5⟩ := sqMap_vec g M a b h1 h2
      exact ⟨c, d, h3, h4, by rw [sqMap_add, h5]⟩
    · rintro ⟨a, b, h1, h2, rfl⟩
      obtain ⟨c, d, h3, h4, h5⟩ := sqMap_vec (inv g) M a b h1 h2
      exact ⟨x + vec 0 c d, ⟨c, d, h3, h4, rfl⟩, by rw [sqMap_add, ← h5, sqMap_inv]⟩
  ends e := by
    obtain ⟨⟨a, b⟩, i⟩ := e
    rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> fin_cases i <;> simp [sqBond, sqMap, Bond.tip, step]
  dist e f := by
    rw [bondDist_mid, bondDist_mid, mid_sq, mid_sq]
    have key : ∀ a b : ℤ, |((-a - -b : ℤ) : ℝ)| = |((a - b : ℤ) : ℝ)| := by
      intro a b; push_cast; rw [← abs_neg]; congr 1; ring
    rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp only [Bool.false_eq_true, ite_true, ite_false, key]
      <;> ring


end SigmaModel.InitialSquare
