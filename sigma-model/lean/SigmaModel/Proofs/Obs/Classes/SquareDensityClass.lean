module

public import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-!
# SquareDensityClass (paper, L1042–L1094)

Identify the regularity predicates and the density formula on a square torus, using the
additive equivalence between the two representations of the plane. Adapted from the project's
earlier development.
-/

public section

open scoped Matrix
open MeasureTheory

namespace SigmaModel
namespace SquareDensityClass

open SquareTorus

variable {n l : ℕ}

private theorem adj_iff (x y : Site l l) :
    (squarePeriods l).Adj x y ∨ x = y ↔ siteDist x y ≤ 1 := by
  constructor
  · rintro (⟨μ, h | h⟩ | rfl)
    · subst h
      rw [siteDist_comm]
      have e : siteDist (x + (squarePeriods l).step μ) x ≤ stepNorm (unitStep μ) := by
        rw [siteDist_comm, ← graphDist_eq]
        exact Nat.sInf_le ⟨unitStep μ, by simp [Periods.step], rfl⟩
      exact e.trans (by fin_cases μ <;> simp [stepNorm, unitStep])
    · subst h
      have e : siteDist (y + (squarePeriods l).step μ) y ≤ stepNorm (unitStep μ) := by
        rw [siteDist_comm, ← graphDist_eq]
        exact Nat.sInf_le ⟨unitStep μ, by simp [Periods.step], rfl⟩
      exact e.trans (by fin_cases μ <;> simp [stepNorm, unitStep])
    · simp [siteDist]
  · intro h
    have h0 : ∀ a b : ZMod l, (a - b).valMinAbs.natAbs = 0 → a = b := fun a b h => by
      rwa [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at h
    have h1 : ∀ a b : ZMod l, (a - b).valMinAbs.natAbs = 1 → b = a + 1 ∨ a = b + 1 := fun a b h =>
      by
      have e := ZMod.coe_valMinAbs (a - b)
      rcases Int.natAbs_eq (a - b).valMinAbs with h2 | h2
      · right; rw [h2, h] at e; push_cast at e; linear_combination -e
      · left; rw [h2, h] at e; push_cast at e; linear_combination e
    unfold siteDist at h
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at h
    rcases Nat.eq_zero_or_pos (x1 - y1).valMinAbs.natAbs with e | e
    · obtain rfl := h0 _ _ e
      rcases Nat.eq_zero_or_pos (x2 - y2).valMinAbs.natAbs with f | f
      · right; rw [h0 _ _ f]
      · left; refine ⟨1, ?_⟩
        rw [step_eq]
        rcases h1 x2 y2 (by omega) with g | g
        · left; simp [step, g]
        · right; simp [step, g]
    · left; refine ⟨0, ?_⟩
      obtain rfl := h0 x2 y2 (by omega)
      rw [step_eq]
      rcases h1 x1 y1 (by omega) with g | g
      · left; simp [step, g]
      · right; simp [step, g]

private theorem connected_iff (P : Finset (Site l l)) :
    (squarePeriods l).Connected P ↔ IsConnectedSupport P := by
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  clear hy
  constructor
  · exact fun h => Relation.ReflTransGen.mono
      (fun a b h => ⟨h.1, (adj_iff a b).mp (Or.inl h.2)⟩ :
        (fun a b => b ∈ P ∧ (squarePeriods l).Adj a b) ≤ fun a b => b ∈ P ∧ siteDist a b ≤ 1) x y h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      rcases (adj_iff _ _).mpr h.2 with h' | h'
      · exact ih.tail ⟨h.1, h'⟩
      · exact h' ▸ ih

private theorem jet_iff (u : ℝ) (o : Site l l) (X : Finset (Bond l))
    (f : Config (Site l l) n → ℝ) (N : ℝ) :
    (squarePeriods l).JetLe 8 u o X f N ↔ SmoothNormLe u o X f N := by
  unfold Periods.JetLe SmoothNormLe
  simp only [diff_eq, graphDist_eq, Nat.lt_succ_iff, Real.norm_eq_abs]
  rfl

private theorem smooth_iff (F : SmoothFamily n l) (M : ℕ) (u s δ : ℝ) :
    TermFamily.IsRegular (𝕜 := ℝ) F (squarePeriods l) 8 M u s δ ↔ F.IsRegular M u s δ := by
  constructor
  · intro h
    refine ⟨h.scale_pos, fun o P X hF => ?_, fun o P X => ?_, h.invariant, fun o P X q hq => ?_, ?_⟩
    · have := h.supp o P X hF; rwa [sites_eq, connected_iff] at this
    · have := h.isLocal o P X; rwa [sites_eq] at this
    · exact h.smooth o P X q (by simpa only [diff_eq] using hq)
    · obtain ⟨N, h1, h2⟩ := h.bound
      exact ⟨N, fun o P X => (jet_iff _ _ _ _ _).mp (h1 o P X), by simpa only [load_eq] using h2⟩
  · intro h
    refine ⟨h.scale_pos, fun o P X hF => ?_, fun o P X => ?_, h.invariant, fun o P X q hq => ?_, ?_⟩
    · rw [sites_eq, connected_iff]; exact h.supp o P X hF
    · rw [sites_eq]; exact h.isLocal o P X
    · exact h.smooth o P X q (by simpa only [diff_eq] using hq)
    · obtain ⟨N, h1, h2⟩ := h.bound
      exact ⟨N, fun o P X => (jet_iff _ _ _ _ _).mpr (h1 o P X), by simpa only [load_eq] using h2⟩

private theorem cover_iff (K : CoverFamily n l) (M : ℕ) (u s κ : ℝ) :
    WeightFamily.IsRegular (𝕜 := ℝ) K (squarePeriods l) M u s κ ↔ K.IsRegular M u s κ := by
  constructor
  · intro h
    refine ⟨h.scale_pos, h.measurable, h.isLocal, fun P J q hK => ?_, h.invariant, ?_⟩
    · have := h.active P J q hK; simpa only [sites_eq, connected_iff, diff_eq] using this
    · obtain ⟨N, h1, h2⟩ := h.bound
      exact ⟨N, h1, by simpa only [load_eq] using h2⟩
  · intro h
    refine ⟨h.scale_pos, h.measurable, h.isLocal, fun P J q hK => ?_, h.invariant, ?_⟩
    · simpa only [sites_eq, connected_iff, diff_eq] using h.active P J q hK
    · obtain ⟨N, h1, h2⟩ := h.bound
      exact ⟨N, h1, by simpa only [load_eq] using h2⟩

/-! ### Part B: transport along an isomorphism of the sites -/

section Transport

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (e : G ≃+ G') {T : Periods G} {T' : Periods G'}

private def edge (x : EdgeOf G) : EdgeOf G' := (e x.1, x.2)

private theorem edge_inj : Function.Injective (edge e) := fun _ _ h =>
  Prod.ext (e.injective (congrArg (fun z => z.1) h)) (congrArg (fun z => z.2) h)

variable (hT : ∀ z, T'.proj z = e (T.proj z))
include hT

private theorem step_map (μ : Fin 2) : T'.step μ = e (T.step μ) := hT _

private theorem tip_map (x : EdgeOf G) : T'.tip (edge e x) = e (T.tip x) := by
  simp only [Periods.tip, edge, step_map e hT, map_add]

private theorem diff_map (q : Config G' n) (x : EdgeOf G) :
    T'.diff q (edge e x) = T.diff (fun y => q (e y)) x := by
  simp only [Periods.diff, tip_map e hT]; rfl

variable [DecidableEq G']

private theorem sites_map (X : Finset (EdgeOf G)) :
    T'.sites (X.image (edge e)) = (T.sites X).image e := by
  classical
  ext y
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · exact ⟨x.1, Or.inl ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨T.tip x, Or.inr ⟨x, hx, rfl⟩, (tip_map e hT x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨x, hx, rfl⟩, tip_map e hT x⟩

omit [DecidableEq G'] in
private theorem graphDist_map (x y : G) : T'.graphDist (e x) (e y) = T.graphDist x y := by
  simp only [Periods.graphDist, hT, ← map_sub, e.injective.eq_iff]

omit [DecidableEq G'] in
private theorem adj_map (x y : G) : T'.Adj (e x) (e y) ↔ T.Adj x y := by
  simp only [Periods.Adj, step_map e hT, ← map_add, e.injective.eq_iff]

private theorem connected_map (P : Finset G) : T'.Connected (P.image e) ↔ T.Connected P := by
  constructor
  · intro h x hx y hy
    have := h _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
    have key := this.lift (p := fun a b => b ∈ P ∧ T.Adj a b) e.symm fun a b hab => by
      obtain ⟨b', hb, rfl⟩ := Finset.mem_image.mp hab.1
      refine ⟨by simpa using hb, ?_⟩
      rw [← adj_map e hT]; simpa using hab.2
    simpa [Function.onFun] using key
  · intro h x hx y hy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    exact (h x hx' y hy').lift e fun a b hab =>
      ⟨Finset.mem_image_of_mem _ hab.1, (adj_map e hT a b).mpr hab.2⟩

private theorem load_map (M : ℕ) (P : Finset G) : T'.load M (P.image e) = T.load M P := by
  have : ∀ h, T'.HasLoad M (P.image e) h ↔ T.HasLoad M P h := by
    intro h
    constructor
    · rintro ⟨c, h1, h2⟩
      refine ⟨fun i => e.symm (c i), fun i => ?_, fun x hx => ?_⟩
      · rw [← graphDist_map e hT]; simpa using h1 i
      · obtain ⟨i, hi, h3⟩ := h2 _ (Finset.mem_image_of_mem e hx)
        refine ⟨i, hi, ?_⟩
        rw [← graphDist_map e hT]; simpa using h3
    · rintro ⟨c, h1, h2⟩
      refine ⟨fun i => e (c i), fun i => by rw [graphDist_map e hT]; exact h1 i, fun x hx => ?_⟩
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, hi, h3⟩ := h2 x hx'
      exact ⟨i, hi, by rw [graphDist_map e hT]; exact h3⟩
  simp only [Periods.load, this]

/-- the pullback of a family -/
private def pullTerm (F : TermFamily ℝ n G') : TermFamily ℝ n G := fun o P X q =>
  F (e o) (P.image e) (X.image (edge e)) fun x => q (e.symm x)

private def pullWeight (K : WeightFamily ℝ n G') : WeightFamily ℝ n G := fun P X q =>
  K (P.image e) (X.image (edge e)) fun x => q (e.symm x)

private theorem jet_map {r : ℕ} {u : ℝ} {o : G} {X : Finset (EdgeOf G)} {f : Config G' n → ℝ}
    {N : ℝ}
    (h : T'.JetLe r u (e o) (X.image (edge e)) f N) :
    T.JetLe r u o X (fun q => f fun x => q (e.symm x)) N := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨a, h1, fun m hm q hq A hA => ?_⟩
  refine h2 m hm (fun x => q (e.symm x)) ?_ (fun j x => A j (e.symm x)) fun j x v => ?_
  · intro x hx
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    rw [diff_map e hT]; simpa using hq x hx'
  · have := hA j (e.symm x) v
    rwa [← graphDist_map e hT, e.apply_symm_apply] at this

private theorem term_map {F : TermFamily ℝ n G'} {r M : ℕ} {u s δ : ℝ}
    (h : F.IsRegular T' r M u s δ) :
    (pullTerm e F).IsRegular T r M u s δ where
  scale_pos := h.scale_pos
  supp o P X hF := by
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hF
    obtain ⟨h1, h2, h3⟩ := h.supp (e o) (P.image e) (X.image (edge e)) fun h0 => hq (by
      simp [pullTerm, h0])
    rw [sites_map e hT] at h1 h2
    exact ⟨by simpa using h1,
      (Finset.image_subset_image_iff e.injective).mp h2, (connected_map e hT P).mp h3⟩
  isLocal o P X q q' hqq := h.isLocal (e o) (P.image e) (X.image (edge e)) fun x hx => by
    rw [sites_map e hT] at hx
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    change q (e.symm (e x)) = q' (e.symm (e x))
    rw [e.symm_apply_apply]; exact hqq x hx'
  invariant o P X g q := h.invariant (e o) (P.image e) (X.image (edge e)) g _
  smooth o P X q hq m A := h.smooth (e o) (P.image e) (X.image (edge e)) (fun x => q (e.symm x))
    (fun x hx => by
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
      rw [diff_map e hT]; simpa using hq x hx') m fun j x => A j (e.symm x)
  bound := by
    obtain ⟨N, h1, h2⟩ := h.bound
    refine ⟨fun o P X => N (e o) (P.image e) (X.image (edge e)), fun o P X => jet_map e hT (h1 _ _
      _),
      fun o S => ?_⟩
    have hinj : Function.Injective fun p : Finset G × Finset (EdgeOf G) =>
        (p.1.image e, p.2.image (edge e)) := fun p p' h => Prod.ext
      (Finset.image_injective e.injective (congrArg Prod.fst h))
      (Finset.image_injective (edge_inj e) (congrArg Prod.snd h))
    have := h2 (e o) (S.image fun p => (p.1.image e, p.2.image (edge e)))
    rw [Finset.sum_image fun x _ y _ h => hinj h] at this
    simpa only [load_map e hT] using this

private theorem weight_map {K : WeightFamily ℝ n G'} {M : ℕ} {u s κ : ℝ}
    (h : K.IsRegular T' M u s κ) :
    (pullWeight e K).IsRegular T M u s κ where
  scale_pos := h.scale_pos
  measurable P J := (h.measurable _ _).comp (Measurable.of_eval fun x => measurable_pi_apply _)
  isLocal P X q q' hqq := h.isLocal (P.image e) (X.image (edge e)) fun x hx => by
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    change q (e.symm (e x)) = q' (e.symm (e x))
    rw [e.symm_apply_apply]; exact hqq x hx'
  active P J q hK := by
    obtain ⟨h1, h2, h3, h4⟩ := h.active (P.image e) (J.image (edge e)) _ hK
    rw [sites_map e hT] at h2
    refine ⟨Finset.image_nonempty.mp h1, (Finset.image_subset_image_iff e.injective).mp h2,
      (connected_map e hT P).mp h3, fun x hx => ?_⟩
    have := h4 _ (Finset.mem_image_of_mem _ hx)
    rw [diff_map e hT] at this; simpa using this
  invariant P X g q := h.invariant (P.image e) (X.image (edge e)) g _
  bound := by
    obtain ⟨N, h1, h2⟩ := h.bound
    refine ⟨fun P X => N (P.image e) (X.image (edge e)), fun P X q => h1 _ _ _, fun x S hS => ?_⟩
    have hinj : Function.Injective fun p : Finset G × Finset (EdgeOf G) =>
        (p.1.image e, p.2.image (edge e)) := fun p p' h => Prod.ext
      (Finset.image_injective e.injective (congrArg Prod.fst h))
      (Finset.image_injective (edge_inj e) (congrArg Prod.snd h))
    have := h2 (e x) (S.image fun p => (p.1.image e, p.2.image (edge e))) fun p hp => by
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image_of_mem _ (hS p hp')
    rw [Finset.sum_image fun x _ y _ h => hinj h] at this
    simpa only [load_map e hT] using this

end Transport

/-! ### Part C: the two planes -/

private theorem coordInt_cast (z : ℤ) : coordInt ((z : ℤ) : ZMod 0) = z := by simp [coordInt]

private theorem cast_coordInt (a : ZMod 0) : ((coordInt a : ℤ) :
    ZMod 0) = a := coordInt_cast (coordInt a)

/-- the two planes -/
private def pl : Site 0 0 ≃+ Lattice where
  toFun := toLattice
  invFun := toPlane
  left_inv x := Prod.ext (cast_coordInt x.1) (cast_coordInt x.2)
  right_inv x := by
    funext μ; fin_cases μ
    · exact coordInt_cast (x 0)
    · exact coordInt_cast (x 1)
  map_add' x y := by funext μ; fin_cases μ <;> rfl

private theorem pl_proj (z : Lattice) :
    Periods.plane.proj z = pl ((squarePeriods 0).proj z) := (pl.right_inv z).symm

private theorem pl_proj' (z : Lattice) :
    (squarePeriods 0).proj z = pl.symm (Periods.plane.proj z) := rfl

private theorem image_symm (P : Finset Lattice) : (P.image pl.symm).image pl = P := by
  ext y; simp

private theorem edge_image_symm (X : Finset (EdgeOf Lattice)) :
    (X.image (edge pl.symm)).image (edge pl) = X := by
  have h : edge pl ∘ edge pl.symm = id := funext fun x => Prod.ext (pl.apply_symm_apply x.1) rfl
  rw [Finset.image_image, h, Finset.image_id]

private theorem smooth_toBulk (D : BulkPart ℝ n) : D.toBulkData.smooth = pullTerm pl D.smooth := rfl
private theorem cover_toBulk (D : BulkPart ℝ n) : D.toBulkData.cover = pullWeight pl D.cover := rfl

/-- a term of the plane is a term of the other plane -/
private theorem smooth_val (D : BulkPart ℝ n) (o : Site 0 0) (P : Finset (Site 0 0))
    (X : Finset (Bond 0))
    (q : Config Lattice n) : D.smooth (pl o) (P.image pl) (X.image (edge pl)) q =
      D.toBulkData.smooth o P X fun x => q (pl x) := by
  rw [smooth_toBulk, pullTerm]; congr 1; funext x; simp

private theorem cover_val (D : BulkPart ℝ n) (P : Finset (Site 0 0)) (X : Finset (Bond 0))
    (q : Config Lattice n) : D.cover (P.image pl) (X.image (edge pl)) q =
      D.toBulkData.cover P X fun x => q (pl x) := by
  rw [cover_toBulk, pullWeight]; congr 1; funext x; simp

private theorem smooth_reg (D : BulkPart ℝ n) (M : ℕ) (u s δ : ℝ) :
    D.smooth.IsRegular Periods.plane 8 M u s δ ↔ D.toBulkData.smooth.IsRegular M u s δ := by
  rw [← smooth_iff]
  constructor
  · intro h; exact term_map pl pl_proj h
  · intro h
    have := term_map pl.symm pl_proj' h
    convert this using 1
    funext o P X q
    have := smooth_val D (pl.symm o) (P.image pl.symm) (X.image (edge pl.symm)) q
    rw [image_symm, edge_image_symm, pl.apply_symm_apply] at this
    exact this

private theorem cover_reg (D : BulkPart ℝ n) (M : ℕ) (u s κ : ℝ) :
    D.cover.IsRegular Periods.plane M u s κ ↔ D.toBulkData.cover.IsRegular M u s κ := by
  rw [← cover_iff]
  constructor
  · intro h; exact weight_map pl pl_proj h
  · intro h
    have := weight_map pl.symm pl_proj' h
    convert this using 1
    funext P X q
    have := cover_val D (P.image pl.symm) (X.image (edge pl.symm)) q
    rw [image_symm, edge_image_symm] at this
    exact this

/-- quantifiers over the two planes -/
private theorem forall_plane {p : Finset Lattice → Finset (EdgeOf Lattice) → Prop} :
    (∀ P X, p P X) ↔ ∀ (P : Finset (Site 0 0)) (X : Finset (Bond 0)),
      p (P.image pl) (X.image (edge pl)) :=
  ⟨fun h P X => h _ _, fun h P X => by
    have := h (P.image pl.symm) (X.image (edge pl.symm))
    rwa [image_symm, edge_image_symm] at this⟩

private theorem forall_config {p : Config Lattice n → Prop} :
    (∀ q, p q) ↔ ∀ q : Config (Site 0 0) n, p fun x => q (pl.symm x) :=
  ⟨fun h q => h _, fun h q => by simpa using h fun x => q (pl x)⟩

private theorem symMap_pl (g : Bool × Bool × Bool) (x : Site 0 0) :
    symMap g (pl x) = pl (sqMap g x) := by
  change toLattice (sqMap g (pl.symm (pl x))) = _
  rw [pl.symm_apply_apply]; rfl

private theorem symEdge_pl (g : Bool × Bool × Bool) (e : Bond 0) :
    symEdge g (edge pl e) = edge pl (sqBond g e) := by
  have : (toPlane (edge pl e).1, (edge pl e).2) = e := Prod.ext (pl.symm_apply_apply e.1) rfl
  simp only [symEdge, this]; rfl

private theorem bulk_iff (D : BulkPart ℝ n) (M : ℕ) (u s δ κ : ℝ) :
    D.IsRegular Finset.univ 8 M u s δ κ ↔ D.toBulkData.IsRegular M u s δ κ := by
  have ht : (∀ (a o : Lattice) (P : Finset Lattice) (X : Finset (EdgeOf Lattice)) q,
      D.smooth (o + a) (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.smooth o P X
          (fun x => q (x + a)) ∧
        D.cover (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.cover P X
            (fun x => q (x + a))) ↔
      ∀ (a o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) q,
        D.toBulkData.smooth (o + a) (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q =
          D.toBulkData.smooth o P X (fun x => q (x + a)) ∧
        D.toBulkData.cover (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q =
          D.toBulkData.cover P X (fun x => q (x + a)) := by
    refine pl.surjective.forall.trans (forall_congr' fun a => pl.surjective.forall.trans
      (forall_congr' fun o => forall_plane.trans (forall₂_congr fun P X => forall_config.trans
        (forall_congr' fun q => ?_))))
    have e1 : (P.image pl).image (· + pl a) = (P.image (· + a)).image pl := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => (map_add pl x a).symm
    have e2 : ((X.image (edge pl)).image fun e => (e.1 + pl a, e.2)) =
        (X.image fun e => (e.1 + a, e.2)).image (edge pl) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => Prod.ext (map_add pl x.1 a).symm rfl
    rw [e1, e2, ← map_add, smooth_val, smooth_val, cover_val, cover_val]
    simp only [← map_add, pl.symm_apply_apply]
  have hs : (∀ g ∈ (Finset.univ : Finset (Bool × Bool × Bool)), ∀ (o : Lattice) (P : Finset Lattice)
        (X : Finset (EdgeOf Lattice)) q,
      D.smooth (symMap g o) (P.image (symMap g)) (X.image (symEdge g)) q = D.smooth o P X
          (fun x => q (symMap g x)) ∧
        D.cover (P.image (symMap g)) (X.image (symEdge g)) q =
          D.cover P X (fun x => q (symMap g x))) ↔
      ∀ g (o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) q,
        D.toBulkData.smooth (sqMap g o) (P.image (sqMap g)) (X.image (sqBond g)) q =
          D.toBulkData.smooth o P X (fun x => q (sqMap g x)) ∧
        D.toBulkData.cover (P.image (sqMap g)) (X.image (sqBond g)) q =
          D.toBulkData.cover P X (fun x => q (sqMap g x)) := by
    refine forall_congr' fun g => (forall_prop_of_true (Finset.mem_univ g)).trans
      (pl.surjective.forall.trans (forall_congr' fun o => forall_plane.trans
        (forall₂_congr fun P X => forall_config.trans (forall_congr' fun q => ?_))))
    have e1 : (P.image pl).image (symMap g) = (P.image (sqMap g)).image pl := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => symMap_pl g x
    have e2 : (X.image (edge pl)).image (symEdge g) = (X.image (sqBond g)).image (edge pl) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => symEdge_pl g x
    rw [e1, e2, symMap_pl, smooth_val, smooth_val, cover_val, cover_val]
    simp only [symMap_pl, pl.symm_apply_apply]
  have ha : (∀ (o : Lattice) (P : Finset Lattice) (X : Finset (EdgeOf Lattice)) (e v : Amb n)
        (h : IsFrame e v),
      D.smooth o P X (fun _ => tilt h 0) = 0 ∧
        iteratedDeriv 2 (fun t : ℝ => D.smooth o P X fun x => tilt h (t * (x 0 - o 0 : ℤ))) 0 = 0) ↔
      ∀ (o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) (e v : Amb n) (h : IsFrame e
        v),
        D.toBulkData.smooth o P X (fun _ => tilt h 0) = 0 ∧
          iteratedDeriv 2 (fun t : ℝ => D.toBulkData.smooth o P X fun x =>
            tilt h (t * (coordInt x.1 - coordInt o.1 : ℤ))) 0 = 0 := by
    refine pl.surjective.forall.trans (forall_congr' fun o => forall_plane.trans
      (forall₂_congr fun P X => ?_))
    simp only [smooth_val]; rfl
  constructor
  · intro h
    exact ⟨(smooth_reg D M u s δ).mp h.smooth, (cover_reg D M u s κ).mp h.cover,
      ht.mp h.translate, hs.mp h.square, ha.mp h.affine⟩
  · intro h
    exact ⟨(smooth_reg D M u s δ).mpr h.smooth, (cover_reg D M u s κ).mpr h.cover,
      ht.mpr h.translate, hs.mpr h.square, ha.mpr h.affine⟩

/-! ### Part D: agreement and density -/

private theorem small_iff (w : ℕ) (P : Finset (Site 0 0)) :
    IsSmallSet w (P.image pl) ↔ IsSmall w P := by
  refine pl.surjective.exists.trans (exists_congr fun c => Finset.forall_mem_image.trans
    (forall₂_congr fun x _ => ?_))
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have e0 : (pl x - pl c) 0 = coordInt x.1 - coordInt c.1 := rfl
  have e1 : (pl x - pl c) 1 = coordInt x.2 - coordInt c.2 := rfl
  set A : ℤ := coordInt x.1 - coordInt c.1
  set B : ℤ := coordInt x.2 - coordInt c.2
  have h1 : (4 * euclNorm (pl x - pl c) ≤ w) ↔ euclNorm (pl x - pl c) ≤ w / 4 := by
    constructor <;> intro h <;> linarith
  rw [h1, euclNorm, e0, e1, Real.sqrt_le_left (by positivity)]
  have h2 : ((A : ℝ) ^ 2 + (B : ℝ) ^ 2 ≤ (w / 4) ^ 2) ↔
      (16 * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) ≤ (w : ℝ) ^ 2) := by
    constructor <;> intro h <;> nlinarith
  rw [h2]
  exact_mod_cast Iff.rfl

private theorem agrees_iff (D : BulkPart ℝ n) (w : ℕ) (F : SmoothFamily n w) (K : CoverFamily n w) :
    D.Agrees (𝕜 := ℝ) (squarePeriods w) w F K ↔ AgreesWithBulk D.toBulkData F K := by
  refine (forall_plane (p := fun P X => _)).trans (forall₂_congr fun P X => ?_)
  rw [small_iff, sites_map pl pl_proj, sites_eq, Finset.image_subset_image_iff pl.injective]
  refine forall₂_congr fun _ _ => forall_congr' fun q => ?_
  obtain ⟨P', hP⟩ : ∃ P', P' = P.image (toTorus w) := ⟨_, rfl⟩
  obtain ⟨X', hX⟩ : ∃ X', X' = X.image fun e => (toTorus w e.1, e.2) := ⟨_, rfl⟩
  have e1 : ∀ d : DecidableEq (Site w w),
      @Finset.image _ _ d (squarePeriods w).proj (P.image pl) = P' := fun d => by
    rw [hP, Finset.image_image]; ext y; simp only [Finset.mem_image]; rfl
  have e2 : ∀ d : DecidableEq (EdgeOf (Site w w)),
      @Finset.image _ _ d (squarePeriods w).projEdge (X.image (edge pl)) = X' := fun d => by
    rw [hX, Finset.image_image]; ext y; simp only [Finset.mem_image]; rfl
  rw [Finset.forall_mem_image, cover_val, e1, e2, hP, hX]
  simp only [smooth_val]
  rfl

private theorem form_eq (S : StepGeometry) (i : ℕ) (b u : ℝ) (a : PolyCoef) (D : BulkPart ℝ n)
    (w : ℕ)
    [NeZero w] (F : SmoothFamily n w) (K : CoverFamily n w) (q : Config (Site w w) n) :
    (squarePeriods w).densityForm (𝕜 := ℝ) S i Finset.univ b u a D.vol F K q =
      densityForm S i b u a D.toBulkData F K q := by
  classical
  have h1 := SquareTorus.energy_eq S i u q
  have h2 := SquareTorus.polySum_eq a b u q
  have h3 : (squarePeriods w).coverSum (𝕜 := ℝ) K u q = coverSum K u q := by
    unfold Periods.coverSum coverSum
    simp only [diff_eq]
    refine Finset.sum_congr (Finset.filter_congr fun Γ _ => ?_) fun _ _ => rfl
    unfold IsSignedCover IsCover
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [Finset.ext_iff]
    refine forall_congr' fun e => ?_
    rw [Finset.mem_biUnion]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  unfold Periods.densityForm densityForm
  rw [h1, h2, h3, ← Real.exp_eq_exp_ℝ]
  have hc : ((Fintype.card (Site w w) : ℕ) : ℝ) = (w : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [hc]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [← Real.exp_add]
  congr 2
  have h4 : (∑ o, ∑ P, ∑ X, if (squarePeriods w).Short u X q then F o P X q else 0) =
      ∑ o, ∑ P, ∑ X, if IsShort u X q then F o P X q else 0 := by
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun P _ =>
      Finset.sum_congr rfl fun X _ => ?_
    have : (squarePeriods w).Short u X q ↔ IsShort u X q := by
      simp only [Periods.Short, IsShort, diff_eq]
    simp only [this]
  rw [h4]
  change _ = D.vol * (w : ℝ) ^ 2 - _ - _ - _
  ring

private theorem guard {φ : ℝ → ℝ} {S : StepGeometry} {L : ℕ} [NeZero L] {C C' b u : ℝ}
    {a : PolyCoef}
    {σ : ℕ → ℕ → ℝ} (hS : S.IsValid φ L C) (ha : CoefBound a σ C') (hb : 0 < b) (hu : 0 < u) (i :
      ℕ) :
    DensityGuard S i Finset.univ b u a where
  strength := hb
  threshold := hu
  radius := hS.pos.2.2
  symmetry := Finset.univ_nonempty
  coef := ⟨σ, C', ha⟩
  rows μ := by
    classical
    refine summable_of_sum_le (fun _ => abs_nonneg _) (c := C) fun A => ?_
    refine le_trans ?_ (hS.bound i μ (A.image Prod.fst))
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := A.image Prod.fst ×ˢ Finset.univ)
      (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩)
      fun _ _ _ => abs_nonneg _).trans ?_
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun ν _ => ?_
    refine le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)
    have := hS.pos.2.2
    positivity

end SquareDensityClass

open SquareDensityClass in
theorem SquareDensityClass.proof : SquareDensityClass.Stmt := by
  intro n w i L _ _ φ S a σ C C' D M b u s δ κ f hS ha hb hu
  refine ⟨bulk_iff D M u s δ κ, ?_⟩
  constructor
  · rintro ⟨F, K, h1, h2, h3, -, h5⟩
    exact ⟨F, K, (smooth_iff F M u s δ).mp h1, (cover_iff K M u s κ).mp h2, (agrees_iff D w F K).mp
      h3,
      fun q => (h5 q).trans (form_eq S i b u a D w F K q)⟩
  · rintro ⟨F, K, h1, h2, h3, h5⟩
    exact ⟨F, K, (smooth_iff F M u s δ).mpr h1, (cover_iff K M u s κ).mpr h2,
      (agrees_iff D w F K).mpr h3, guard hS ha hb hu i,
      fun q => (h5 q).trans (form_eq S i b u a D w F K q).symm⟩

end SigmaModel
