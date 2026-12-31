module

public import SigmaModel.Proofs.Obs.Initial.SquareIdentity
public import SigmaModel.Proofs.Obs.Initial.GeneralWeights

/-!
# InitialDensity (paper L1096–L1103)
Projection of component weights onto arbitrary long-period tori and the bulk symmetries.
Adapted from an earlier version in this project.
-/

@[expose] public section

open scoped Classical

namespace SigmaModel.InitialGeneral

variable {n : ℕ} {G : Type} [AddCommGroup G] {T : Periods G}

theorem linked_image {M : ℕ} {τ : Bond 0 → EdgeOf G} {J : Finset (Bond 0)}
    (ht : ∀ a ∈ J, ∀ b ∈ J, (Disjoint (near T M (τ a)) (near T M (τ b)) ↔ Disjoint
      (InitialSquare.near M a) (InitialSquare.near M b))) :
    Linked T M (J.image τ) ↔ InitialSquare.Linked M J := by
  constructor
  · intro h
    have key : ∀ e ∈ J, ∀ y, Relation.ReflTransGen (Touch T M (J.image τ)) (τ e) y →
        ∀ f ∈ J, τ f = y → Relation.ReflTransGen (InitialSquare.Touch M J) e f := by
      intro e he y hy
      induction hy with
      | refl =>
        intro f hf hfe
        refine .single ⟨he, hf, fun hd => ?_⟩
        have := (ht e he f hf).mpr hd
        rw [hfe, disjoint_self] at this
        exact absurd (this ▸ base_mem_near (T := T) M (τ e)) (Finset.notMem_empty _)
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

theorem weight_map (S : StepGeometry) {M : ℕ} (β u : ℝ) {σ : Site 0 0 → G} {τ : Bond 0 → EdgeOf G}
    {P : Finset (Site 0 0)} {J : Finset (Bond 0)} {q : Config (G) n} {q0 : Config (Site 0 0) n}
    (hinj : Set.InjOn σ (P ∪ InitialSquare.ballUnion M J : Finset (Site 0 0)))
    (tinj : Set.InjOn τ (J ∪ InitialSquare.innerBonds P : Finset (Bond 0)))
    (hnear : ∀ e, (InitialSquare.near M e).image σ = near T M (τ e))
    (hin : innerBonds T (P.image σ) = (InitialSquare.innerBonds P).image τ)
    (hdiff : ∀ e, ‖T.diff q (τ e)‖ = ‖bondDiff q0 e‖)
    (hoff : P = InitialSquare.ballUnion M J → ∀ e ∈ InitialSquare.innerBonds P, (Off T S.rStar u
      (J.image τ) q (τ e) ↔ InitialSquare.Off S.rStar u J q0 e)) :
    weight T S M β u (P.image σ) (J.image τ) q = InitialSquare.weight S M β u P J q0 := by
  have hball : (InitialSquare.ballUnion M J).image σ = ballUnion T M (J.image τ) := by
    rw [InitialSquare.ballUnion, Finset.biUnion_image, ballUnion, Finset.image_biUnion]
    exact Finset.biUnion_congr rfl fun e _ => hnear e
  have hP : P.image σ = ballUnion T M (J.image τ) ↔ P = InitialSquare.ballUnion M J := by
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
  have hlink : Linked T M (J.image τ) ↔ InitialSquare.Linked M J := by
    refine linked_image fun a ha b hb => ?_
    rw [← hnear, ← hnear]
    refine InitialSquare.disjoint_image_of_injOn (hinj.mono ?_)
    intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, InitialSquare.mem_ballUnion] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inr ⟨a, ha, hx⟩
    · exact Or.inr ⟨b, hb, hx⟩
  have hshape : Shape T M (P.image σ) (J.image τ) ↔ InitialSquare.Shape M P J := by
    rw [Shape, InitialSquare.Shape, Finset.image_nonempty, hP, hlink]
  have hlong : (∀ e ∈ J.image τ, u < ‖T.diff q e‖) ↔ ∀ e ∈ J, u < ‖bondDiff q0 e‖ := by
    simp only [Finset.forall_mem_image, hdiff]
  unfold weight InitialSquare.weight
  by_cases hS : InitialSquare.Shape M P J
  · have hr : removed T S M u (J.image τ) q = InitialSquare.removed S M u J q0 := by
      unfold removed InitialSquare.removed
      rw [← (hP.mpr hS.2.1), hin, ← hS.2.1]
      congr 1
      · rw [Finset.sum_image fun a ha b hb h => tinj (by simp_all) (by simp_all) h]
        exact Finset.sum_congr rfl fun e _ => by rw [hdiff]
      · rw [Finset.sum_image fun a ha b hb h => tinj (by simp_all) (by simp_all) h]
        exact Finset.sum_congr rfl fun e he => by rw [hdiff, hoff hS.2.1 e he]
    simp only [hshape, hlong, hr]
  · rw [ite_eq_right fun h => hS (hshape.mp h.1), ite_eq_right fun h => hS h.1]

/-- Projection of the coordinate box. -/
theorem image_box (M : ℕ) (x : Site 0 0) :
    (InitialSquare.box M x).image (T.proj ∘ toLattice) =
      box T M (T.proj (toLattice x)) := by
  ext y
  simp only [Finset.mem_image, InitialSquare.mem_box, mem_box]
  constructor
  · rintro ⟨z, ⟨a,b,ha,hb,rfl⟩, rfl⟩
    exact ⟨a,b,ha,hb, by simp [LocSiteSums.toLattice_add, vec,
      InitialSquare.vec]; rfl⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    refine ⟨x + InitialSquare.vec 0 a b, ⟨a,b,ha,hb,rfl⟩, ?_⟩
    simp [LocSiteSums.toLattice_add, vec, InitialSquare.vec]
    rfl

theorem image_near (M : ℕ) (e : Bond 0) :
    (InitialSquare.near M e).image (T.proj ∘ toLattice) = near T M (tb T e) := by
  rw [InitialSquare.near, Finset.image_union, image_box, image_box, near, tb_tip]
  rfl

private theorem box_radius {M : ℕ} {x y : Site 0 0} (h : y ∈ InitialSquare.box M x) :
    euclNorm (toLattice y - toLattice x) ≤ 2 * M := by
  obtain ⟨a,b,ha,hb,rfl⟩ := InitialSquare.mem_box.mp h
  rw [LocSiteSums.toLattice_add, add_sub_cancel_left]
  refine (ObsLoads.euclNorm_le_stepNorm _).trans ?_
  change ((a.natAbs + b.natAbs : ℕ) : ℝ) ≤ 2 * M
  rw [Int.abs_eq_natAbs] at ha hb
  have h1 : a.natAbs ≤ M := by omega
  have h2 : b.natAbs ≤ M := by omega
  exact_mod_cast (show a.natAbs + b.natAbs ≤ 2 * M by omega)

private theorem plane_inj {w r : ℝ} (hT : T.Long w) (hr : 2 * r < w)
    {c x y : Site 0 0} (hx : euclNorm (toLattice x - toLattice c) ≤ r)
    (hy : euclNorm (toLattice y - toLattice c) ≤ r)
    (h : T.proj (toLattice x) = T.proj (toLattice y)) : x = y := by
  have hi : Function.Injective toLattice := by
    intro a b hab
    exact Prod.ext (congrFun hab 0) (congrFun hab 1)
  apply hi
  by_contra hne
  have h₁ := hT (toLattice x - toLattice y) (sub_ne_zero.mpr hne) (by rw [map_sub,h,sub_self])
  have h₂ := ObsLoads.euclNorm_add_le (toLattice x - toLattice c)
    (-(toLattice y - toLattice c))
  rw [ObsLoads.euclNorm_neg, show toLattice x - toLattice c +
    -(toLattice y - toLattice c) = toLattice x - toLattice y by abel] at h₂
  linarith only [h₁, h₂, hx, hy, hr]

private theorem radius_move {c x y : Site 0 0} {r : ℝ} {M : ℕ}
    (hx : euclNorm (toLattice x - toLattice c) ≤ r)
    (hy : y ∈ InitialSquare.box M x) :
    euclNorm (toLattice y - toLattice c) ≤ r + 2 * M := by
  have h := ObsLoads.euclNorm_add_le (toLattice y - toLattice x)
    (toLattice x - toLattice c)
  rw [show toLattice y - toLattice x + (toLattice x - toLattice c) =
    toLattice y - toLattice c by abel] at h
  exact (h.trans (add_le_add (box_radius hy) hx)).trans (by rw [add_comm])

private theorem plane_eq (x : Site 0 0) : toPlane (toLattice x) = x := rfl

private theorem proj_sub (x y : Site 0 0) :
    T.proj (toLattice (x - y)) = T.proj (toLattice x) - T.proj (toLattice y) := by
  have h := LocSiteSums.toLattice_add (x - y) y
  rw [sub_add_cancel] at h
  rw [eq_sub_iff_add_eq, ← map_add, ← h]

/-- Agreement on supports inside the small Euclidean ball (L1049, L1096). -/
theorem weight_agree (S : StepGeometry) (hR : 0 < S.rStar) {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hlog : S.rStar * Real.log (2 / u) + 2 ≤ M) {w : ℝ} (hw : 20 * M ≤ w)
    (hM : 4 ≤ M) (hT : T.Long w) (β : ℝ) {P : Finset (Site 0 0)}
    {X : Finset (Bond 0)} {c : Site 0 0}
    (hc : ∀ x ∈ P, 4 * euclNorm (toLattice x - toLattice c) ≤ w)
    (hX : bondSites X ⊆ P) (q : Config G n) :
    weight T S M β u (P.image (T.proj ∘ toLattice)) (X.image (tb T)) q =
      InitialSquare.weight S M β u P X (T.extend q) := by
  set r : ℝ := w / 4 + 2 * M + 2 with hr
  have hM' : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hrw : 2 * r < w := by rw [hr]; linarith only [hw, hM']
  have hXP : X ⊆ InitialSquare.innerBonds P := fun e he => InitialSquare.mem_innerBonds.mpr
    ⟨hX (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
      hX (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩
  have hPc : ∀ x ∈ P, euclNorm (toLattice x - toLattice c) ≤ w / 4 := by
    intro x hx
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact hc x hx
  have rP : ∀ x ∈ P, euclNorm (toLattice x - toLattice c) ≤ r := by
    intro x hx
    exact (hPc x hx).trans (by rw [hr]; linarith only [hM'])
  have rB : ∀ x ∈ InitialSquare.ballUnion M X,
      euclNorm (toLattice x - toLattice c) ≤ r := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := InitialSquare.mem_ballUnion.mp hx
    have h1 := InitialSquare.mem_innerBonds.mp (hXP he)
    rcases Finset.mem_union.mp hxe with h | h
    · exact (radius_move (hPc _ h1.1) h).trans (by rw [hr]; linarith only)
    · exact (radius_move (hPc _ h1.2) h).trans (by rw [hr]; linarith only)
  have tinj : Set.InjOn (tb T) (InitialSquare.innerBonds P : Finset (Bond 0)) := by
    intro a ha b hb h
    have h1 := plane_inj hT hrw (rP _ (InitialSquare.mem_innerBonds.mp ha).1)
      (rP _ (InitialSquare.mem_innerBonds.mp hb).1) (congrArg Prod.fst h)
    exact Prod.ext h1 (congrArg (fun z : EdgeOf G => z.2) h)
  refine weight_map S β u ?_ (by rwa [Finset.union_eq_right.mpr hXP])
    (fun e => image_near M e) ?_ (fun e => by rw [extend_diff]) fun hPB e he => ?_
  · intro x hx y hy h
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    exact plane_inj hT hrw (hx.elim (rP x) (rB x)) (hy.elim (rP y) (rB y)) h
  · ext e
    simp only [mem_innerBonds, InitialSquare.mem_innerBonds, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, hxe⟩, ⟨z, hz, hze⟩⟩
      have h1 : tb T (x, e.2) = e := Prod.ext hxe rfl
      have h2 : T.proj (toLattice (Bond.tip (l := 0) (x, e.2))) = T.proj (toLattice z) := by
        rw [← tb_tip, h1]; exact hze.symm
      have h3 : euclNorm (toLattice (Bond.tip (l := 0) (x, e.2)) - toLattice c) ≤ r := by
        refine (radius_move (hPc x hx) (InitialSquare.tip_mem_box (l := 0) (x,e.2))).trans ?_
        rw [hr]
        norm_num
      have h4 := plane_inj hT hrw h3 (rP z hz) h2
      exact ⟨(x, e.2), ⟨hx, h4 ▸ hz⟩, h1⟩
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, (tb_tip a).symm⟩⟩
  · set t := toPlane (T.lift (T.proj (toLattice e.1))) - e.1 with ht
    have ht0 : T.proj (toLattice t) = 0 := by
      rw [ht, proj_sub, LocSiteSums.toLattice_toPlane, T.proj_lift, sub_self]
    have hlift : toPlane (T.lift (tb T e).1) = e.1 + t := by rw [ht]; simp [tb]
    have hlift0 : ((liftSite e.1, e.2) : Bond 0) = e := by rw [InitialSquare.liftSite_zero]
    unfold Off InitialSquare.Off
    rw [hlift, hlift0]
    constructor
    · rintro ⟨f, hf, hlt⟩
      obtain ⟨f0, hf0, hff⟩ := Finset.mem_image.mp hf
      have hd : bondDist (e.1 + t, (tb T e).2) f = bondDist e (f.1 - t, f.2) :=
        InitialSquare.bondDist_shift _ _ _ _ _
      have h1 := InitialSquare.dist_of_off hR hu hlog
        (LocSiteSums.plane_chord_le_two _ _) hlt
      rw [hd] at h1 hlt
      have h2 := (InitialSquare.mem_box_of_dist h1).2
      have h3 : euclNorm (toLattice (f.1 - t) - toLattice c) ≤ r := by
        refine (radius_move (hPc _ (InitialSquare.mem_innerBonds.mp he).1) h2).trans ?_
        rw [hr]
        have hsub : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
        linarith only [hsub]
      have h4 : f0.1 = f.1 - t := by
        refine plane_inj hT hrw (rP _ (InitialSquare.mem_innerBonds.mp (hXP hf0)).1) h3 ?_
        rw [proj_sub, ht0, sub_zero]; exact congrArg Prod.fst hff
      have h5 : f0 = (f.1 - t, f.2) := Prod.ext h4 (congrArg (fun z : EdgeOf G => z.2) hff)
      refine ⟨f0, hf0, ?_⟩
      rw [← h5] at hlt
      rwa [InitialSquare.unfold_diff, InitialSquare.tb_zero, extend_diff, hff, ← extend_diff]
    · rintro ⟨f, hf, hlt⟩
      rw [InitialSquare.tb_zero] at hf
      have h1 : tb T (f.1 + t, f.2) = tb T f :=
        Prod.ext (by simp [tb, LocSiteSums.toLattice_add, ht0]) rfl
      refine ⟨(f.1 + t, f.2), by rw [h1]; exact Finset.mem_image_of_mem _ hf, ?_⟩
      have hd : bondDist (e.1 + t, (tb T e).2) (f.1 + t, f.2) = bondDist e f :=
        (InitialSquare.bondDist_shift _ _ _ _ _).trans (by rw [add_sub_cancel_right]; rfl)
      rw [hd, extend_diff, h1]
      rwa [InitialSquare.unfold_diff, InitialSquare.tb_zero, extend_diff] at hlt

private theorem lattice_injective : Function.Injective toLattice := by
  intro a b hab
  exact Prod.ext (congrFun hab 0) (congrFun hab 1)

private theorem planeEdge_injective : Function.Injective (tb Periods.plane) := by
  intro a b hab
  exact Prod.ext (lattice_injective (congrArg Prod.fst hab)) (congrArg (fun z : EdgeOf Lattice =>
    z.2) hab)

private theorem planeEdge_surjective : Function.Surjective (tb Periods.plane) := by
  intro e
  exact ⟨(toPlane e.1,e.2), Prod.ext (LocSiteSums.toLattice_toPlane _) rfl⟩

/-- The two representations of the plane give equal component weights. -/
theorem plane_weight (S : StepGeometry) (M : ℕ) (β u : ℝ) (P : Finset (Site 0 0))
    (J : Finset (Bond 0)) (q : Config Lattice n) :
    weight Periods.plane S M β u (P.image toLattice) (J.image (tb Periods.plane)) q =
      InitialSquare.weight S M β u P J (fun x => q (toLattice x)) := by
  have hp : @Finset.image (Site 0 0) Lattice (Classical.decEq _) toLattice P =
      P.image toLattice := by
    congr 1
    exact Subsingleton.elim _ _
  have hj : @Finset.image (Bond 0) (EdgeOf Lattice)
      (@instDecidableEqProd Lattice (Fin 2) (Classical.decEq _) inferInstance)
      (tb Periods.plane) J = J.image (tb Periods.plane) := by
    ext e
    simp only [Finset.mem_image]
  rw [← hp, ← hj]
  apply weight_map (T := Periods.plane) S (M := M) β u (σ := toLattice)
    (τ := tb Periods.plane) (P := P) (J := J) (q := q) (q0 := fun x => q (toLattice x))
  · exact lattice_injective.injOn
  · exact planeEdge_injective.injOn
  · intro e
    exact image_near (T := Periods.plane) M e
  · ext f
    obtain ⟨f, rfl⟩ := planeEdge_surjective f
    rw [mem_innerBonds, tb_tip]
    simp only [Finset.mem_image, planeEdge_injective.eq_iff, exists_eq_right,
      InitialSquare.mem_innerBonds]
    change (∃ a ∈ P, toLattice a = toLattice f.1) ∧
      (∃ a ∈ P, toLattice a = toLattice f.tip) ↔ _
    simp only [lattice_injective.eq_iff, exists_eq_right]
  · intro e
    rw [← extend_diff]
    rfl
  · intro _ e he
    unfold Off InitialSquare.Off
    simp only [Finset.mem_image, planeEdge_injective.eq_iff, exists_eq_right,
      InitialSquare.liftSite_zero, InitialSquare.tb_zero, InitialSquare.unfold_diff]
    change (∃ f : Bond 0, f ∈ J ∧
      u * Real.exp (bondDist (toPlane (toLattice e.1),e.2) f / S.rStar) <
        ‖bondDiff (fun x => q (toLattice x)) f‖) ↔ _
    rw [plane_eq]

private theorem image_lattice_surj (P : Finset Lattice) :
    ∃ P0 : Finset (Site 0 0), P0.image toLattice = P := by
  refine ⟨P.image toPlane, ?_⟩
  rw [Finset.image_image]
  simp [show toLattice ∘ toPlane = id by funext x; exact LocSiteSums.toLattice_toPlane x]

private theorem image_edge_surj (J : Finset (EdgeOf Lattice)) :
    ∃ J0 : Finset (Bond 0), J0.image (tb Periods.plane) = J := by
  refine ⟨J.image (fun e => (toPlane e.1,e.2)), ?_⟩
  rw [Finset.image_image]
  simp [show tb Periods.plane ∘ (fun e : EdgeOf Lattice => (toPlane e.1,e.2)) = id by
    funext e
    exact Prod.ext (LocSiteSums.toLattice_toPlane _) rfl]

theorem plane_translate (S : StepGeometry) (M : ℕ) (β u : ℝ) (a : Lattice)
    (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) (q : Config Lattice n) :
    weight Periods.plane S M β u (P.image (· + a))
      (J.image fun e => (e.1 + a,e.2)) q =
      weight Periods.plane S M β u P J (fun x => q (x + a)) := by
  obtain ⟨P0,rfl⟩ := image_lattice_surj P
  obtain ⟨J0,rfl⟩ := image_edge_surj J
  have ha := LocSiteSums.toLattice_toPlane a
  have hP : ((P0.image toLattice).image (· + a)) =
      (P0.image (· + toPlane a)).image toLattice := by
    simp only [Finset.image_image, Function.comp_def, LocSiteSums.toLattice_add, ha]
  have hJ : ((J0.image (tb Periods.plane)).image (fun e => (e.1 + a,e.2))) =
      (J0.image (fun e => (e.1 + toPlane a,e.2))).image (tb Periods.plane) := by
    simp only [Finset.image_image, Function.comp_def, tb, Periods.plane, AddMonoidHom.id_apply,
      LocSiteSums.toLattice_add, ha]
  rw [hP, hJ, plane_weight, plane_weight,
    InitialSquare.weight_sym S β u (InitialSquare.sym_translate (toPlane a))]
  simp only [LocSiteSums.toLattice_add, ha]

theorem plane_square (S : StepGeometry) (M : ℕ) (β u : ℝ)
    (g : Bool × Bool × Bool) (P : Finset Lattice) (J : Finset (EdgeOf Lattice))
    (q : Config Lattice n) :
    weight Periods.plane S M β u (P.image (symMap g)) (J.image (symEdge g)) q =
      weight Periods.plane S M β u P J (fun x => q (symMap g x)) := by
  obtain ⟨P0,rfl⟩ := image_lattice_surj P
  obtain ⟨J0,rfl⟩ := image_edge_surj J
  have hP : ((P0.image toLattice).image (symMap g)) =
      (P0.image (sqMap g)).image toLattice := by
    simp only [Finset.image_image, Function.comp_def, symMap, plane_eq]
  have hJ : ((J0.image (tb Periods.plane)).image (symEdge g)) =
      (J0.image (sqBond g)).image (tb Periods.plane) := by
    simp only [Finset.image_image, Function.comp_def, tb, Periods.plane, AddMonoidHom.id_apply,
      symEdge, plane_eq]
  rw [hP, hJ, plane_weight, plane_weight,
    InitialSquare.weight_sym S β u (InitialSquare.sym_square g)]
  simp only [symMap, plane_eq]

theorem agrees (S : StepGeometry) (hR : 0 < S.rStar) {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hlog : S.rStar * Real.log (2 / u) + 2 ≤ M) {w : ℝ} (hw : 20 * M ≤ w)
    (hM : 4 ≤ M) (hT : T.Long w) (β : ℝ) :
    (⟨0, 0, weight Periods.plane S M β u⟩ : BulkPart ℝ n).Agrees T w
      0 (weight T S M β u) := by
  intro P X hP hX q
  constructor
  · exact fun _ _ => rfl
  obtain ⟨P0,rfl⟩ := image_lattice_surj P
  obtain ⟨X0,rfl⟩ := image_edge_surj X
  obtain ⟨c,hc⟩ := hP
  have hc' : ∀ x ∈ P0, 4 * euclNorm (toLattice x - toLattice (toPlane c)) ≤ w := by
    intro x hx
    rw [LocSiteSums.toLattice_toPlane]
    exact hc _ (Finset.mem_image_of_mem _ hx)
  have hX' : bondSites X0 ⊆ P0 := by
    intro x hx
    apply lattice_injective.mem_finset_image.mp
    apply hX
    rw [bondSites, Finset.mem_union] at hx
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
    rcases hx with hx | hx
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact Or.inl ⟨tb Periods.plane e, ⟨e,he,rfl⟩, rfl⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact Or.inr ⟨tb Periods.plane e, ⟨e,he,rfl⟩, tb_tip e⟩
  change weight T S M β u ((P0.image toLattice).image T.proj)
    ((X0.image (tb Periods.plane)).image T.projEdge) q =
      weight Periods.plane S M β u (P0.image toLattice) (X0.image (tb Periods.plane))
        (fun x => q (T.proj x))
  rw [plane_weight, Finset.image_image, Finset.image_image]
  exact weight_agree S hR hu hlog hw hM hT β hc' hX' q

end SigmaModel.InitialGeneral
