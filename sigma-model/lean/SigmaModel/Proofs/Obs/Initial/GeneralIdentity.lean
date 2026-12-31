module

public import SigmaModel.Proofs.Obs.Initial.GeneralWeights
public import SigmaModel.Proofs.Obs.Initial.SquareIdentity

/-!
# InitialDensity (L1096–L1103)
The unique component cover and the exact level-zero density identity.
Adapted from an earlier version in this project.
-/

@[expose] public section

open scoped Classical
namespace SigmaModel.InitialGeneral

variable {n : ℕ} {G : Type} [AddCommGroup G] {T : Periods G}

/-! ### The density identity -/

section identity


/-- the class of `e` among the long bonds -/
noncomputable def cls (T : Periods G) (M : ℕ) (D : Finset (EdgeOf G)) (e : EdgeOf G) : Finset
  (EdgeOf G) :=
  D.filter fun f => Relation.ReflTransGen (Touch T M D) e f

theorem mem_cls {M : ℕ} {D : Finset (EdgeOf G)} {e f : EdgeOf G} :
    f ∈ cls T M D e ↔ f ∈ D ∧ Relation.ReflTransGen (Touch T M D) e f := by simp [cls]

theorem rtg_symm {M : ℕ} {D : Finset (EdgeOf G)} {e f : EdgeOf G} (h : Relation.ReflTransGen (Touch
  T M D) e f) :
    Relation.ReflTransGen (Touch T M D) f e := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head h.symm

theorem cls_eq {M : ℕ} {D : Finset (EdgeOf G)} {e f : EdgeOf G} (h : Relation.ReflTransGen (Touch T
  M D) e f) :
    cls T M D e = cls T M D f := by
  ext g
  rw [mem_cls, mem_cls]
  exact and_congr_right fun _ => ⟨fun h' => (rtg_symm h).trans h', fun h' => h.trans h'⟩

theorem cls_linked {M : ℕ} {D : Finset (EdgeOf G)} {e : EdgeOf G} : Linked T M (cls T M D e) := by
  have key : ∀ f, Relation.ReflTransGen (Touch T M D) e f → Relation.ReflTransGen (Touch T M (cls T
    M D e)) e f := by
    intro f hf
    induction hf with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ⟨mem_cls.mpr ⟨h2.1, h1⟩, mem_cls.mpr ⟨h2.2.1, h1.tail h2⟩,
      h2.2.2⟩
  intro a ha b hb
  exact (rtg_symm (key a (mem_cls.mp ha).2)).trans (key b (mem_cls.mp hb).2)

/-- the only cover which contributes -/
noncomputable def theCover (T : Periods G) (M : ℕ) (D : Finset (EdgeOf G)) : Finset (Finset (G) ×
  Finset (EdgeOf G)) :=
  D.image fun e => (ballUnion T M (cls T M D e), cls T M D e)

theorem theCover_disjoint {M : ℕ} {D : Finset (EdgeOf G)} {α β : Finset (G) × Finset (EdgeOf G)}
    (hα : α ∈ theCover T M D) (hβ : β ∈ theCover T M D) {x : G} (h1 : x ∈ α.1) (h2 : x ∈ β.1) : α =
      β := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hα
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨a, ha, hxa⟩ := mem_ballUnion.mp h1
  obtain ⟨b, hb, hxb⟩ := mem_ballUnion.mp h2
  have hab : Touch T M D a b := ⟨(mem_cls.mp ha).1, (mem_cls.mp hb).1, Finset.not_disjoint_iff.mpr
    ⟨x, hxa, hxb⟩⟩
  have : cls T M D e = cls T M D f :=
    cls_eq (((mem_cls.mp ha).2.tail hab).trans (rtg_symm (mem_cls.mp hb).2))
  simp only [this]

theorem theCover_biUnion (M : ℕ) (D : Finset (EdgeOf G)) : (theCover T M D).biUnion Prod.snd = D :=
  by
  ext e
  simp only [Finset.mem_biUnion, theCover, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, h⟩; exact (mem_cls.mp h).1
  · intro he; exact ⟨_, ⟨e, he, rfl⟩, mem_cls.mpr ⟨he, .refl⟩⟩

theorem theCover_isCover (M : ℕ) (D : Finset (EdgeOf G)) : IsSignedCover D (theCover T M D) := by
  refine ⟨fun α hα β hβ hne => ?_, fun α hα => ?_, fun e => ?_⟩
  · rw [Function.onFun, Finset.disjoint_left]
    exact fun x h1 h2 => hne (theCover_disjoint hα hβ h1 h2)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hα
    exact ⟨e, mem_cls.mpr ⟨he, .refl⟩⟩
  · exact ⟨fun he => Finset.mem_biUnion.mp
        ((theCover_biUnion (T := T) M D).symm ▸ he),
      fun he => (theCover_biUnion (T := T) M D) ▸ Finset.mem_biUnion.mpr he⟩

theorem theCover_shape {M : ℕ} {D : Finset (EdgeOf G)} {α : Finset (G) × Finset (EdgeOf G)} (hα : α
  ∈ theCover T M D) :
    Shape T M α.1 α.2 := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hα
  exact ⟨⟨e, mem_cls.mpr ⟨he, .refl⟩⟩, rfl, cls_linked⟩

theorem cover_unique {M : ℕ} {D : Finset (EdgeOf G)} {Γ : Finset (Finset (G) × Finset (EdgeOf G))}
    (h : IsSignedCover D Γ) (hS : ∀ α ∈ Γ, Shape T M α.1 α.2) : Γ = theCover T M D := by
  obtain ⟨hd, -, hu⟩ := h
  have hU : Γ.biUnion Prod.snd = D := by
    ext e
    rw [Finset.mem_biUnion, hu e]
  have hsub : ∀ α ∈ Γ, α.2 ⊆ D := fun α hα e he => hU ▸ Finset.mem_biUnion.mpr ⟨α, hα, he⟩
  have hcls : ∀ α ∈ Γ, ∀ e ∈ α.2, α = (ballUnion T M (cls T M D e), cls T M D e) := by
    intro α hα e he
    have h2 : α.2 = cls T M D e := by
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



variable [Fintype G]

/-- the long bonds -/
noncomputable def longB (T : Periods G) (u : ℝ) (q : Config (G) n) : Finset (EdgeOf G) :=
  Finset.univ.filter fun e => u < ‖T.diff q e‖

theorem mem_longB {u : ℝ} {q : Config (G) n} {e : EdgeOf G} : e ∈ longB T u q ↔ u < ‖T.diff q e‖ :=
  by
  simp [longB]

theorem coverSum_weight (S : StepGeometry) (hR : 0 < S.rStar) {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hlog : S.rStar * Real.log (2 / u) + 2 ≤ M) (β : ℝ) (q : Config (G) n) :
    T.coverSum (weight T S M β u) u q = Real.exp (-(β * (∑ e ∈ longB T u q, (‖T.diff q e‖ ^ 2 / 2 -
      S.dStar * u * ‖T.diff q e‖) +
      ∑ e, if ‖T.diff q e‖ ≤ u ∧ Off T S.rStar u (longB T u q) q e then (1 - S.c₀) * ‖T.diff q e‖ ^
        2 / 2 else 0))) := by
  have h1 : T.coverSum (weight T S M β u) u q = ∏ α ∈ theCover T M (longB T u q), weight T S M β u
    α.1 α.2 q := by
    unfold Periods.coverSum
    refine Finset.sum_eq_single (theCover T M (longB T u q)) (fun Γ hΓ hne => ?_) fun h => ?_
    · by_contra h0
      refine hne (cover_unique (Finset.mem_filter.mp hΓ).2 fun α hα => ?_)
      have := Finset.prod_ne_zero_iff.mp h0 α hα
      unfold weight at this
      split_ifs at this with hS
      · exact hS.1
      · exact absurd rfl this
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, theCover_isCover (T := T) M _⟩) h
  have h2 : ∀ α ∈ theCover T M (longB T u q), weight T S M β u α.1 α.2 q = Real.exp (-(β * removed T
    S M u α.2 q)) := by
    intro α hα
    unfold weight
    refine ite_eq_left ⟨theCover_shape hα, fun e he => mem_longB.mp ?_⟩
    rw [← theCover_biUnion (T := T) M (longB T u q)]
    exact Finset.mem_biUnion.mpr ⟨α, hα, he⟩
  rw [h1, Finset.prod_congr rfl h2, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 2
  simp only [removed, Finset.sum_add_distrib]
  congr 1
  · conv_rhs => rw [← theCover_biUnion (T := T) M (longB T u q)]
    refine (Finset.sum_biUnion fun α hα β hβ hne => ?_).symm
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    refine hne (theCover_disjoint hα hβ (x := e.1) ?_ ?_)
    · rw [(theCover_shape hα).2.1]; exact (mem_innerBonds.mp (sub_innerBonds _ h1)).1
    · rw [(theCover_shape hβ).2.1]; exact (mem_innerBonds.mp (sub_innerBonds _ h2)).1
  · have h3 : ∀ α ∈ theCover T M (longB T u q), (∑ e ∈ innerBonds T (ballUnion T M α.2),
        if ‖T.diff q e‖ ≤ u ∧ Off T S.rStar u α.2 q e then (1 - S.c₀) * ‖T.diff q e‖ ^ 2 / 2 else 0)
          =
        ∑ e, if e ∈ innerBonds T α.1 ∧ ‖T.diff q e‖ ≤ u ∧ Off T S.rStar u α.2 q e then
          (1 - S.c₀) * ‖T.diff q e‖ ^ 2 / 2 else 0 := by
      intro α hα
      rw [← (theCover_shape hα).2.1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈
        innerBonds T α.1)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ innerBonds T α.1)) fun e he =>
        ite_eq_right fun h => (Finset.mem_filter.mp he).2 h.1, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      exact Finset.sum_congr rfl fun e he => by simp only [he, true_and]
    rw [Finset.sum_congr rfl h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hoff : ‖T.diff q e‖ ≤ u ∧ Off T S.rStar u (longB T u q) q e
    · rw [ite_eq_left hoff]
      obtain ⟨hs, f, hf, hlt⟩ := hoff
      have hd := InitialSquare.dist_of_off hR hu hlog (LocSiteSums.plane_chord_le_two _ _) hlt
      have hbox := (InitialSquare.mem_box_of_dist hd).1
      have hM : 1 ≤ M := by
        have : 0 ≤ bondDist (toPlane (T.lift e.1), e.2) f := by unfold bondDist; positivity
        exact_mod_cast (by linarith : (1 : ℝ) ≤ M)
      have hbase : e.1 ∈ box T (M - 1) (tb T f).1 := by
        obtain ⟨a, b, ha, hb, hab⟩ := InitialSquare.mem_box.mp hbox
        refine mem_box.mpr ⟨a,b,ha,hb,?_⟩
        have hp := congrArg (T.proj ∘ toLattice) hab
        change T.proj (toLattice (toPlane (T.lift e.1))) =
          T.proj (toLattice (f.1 + InitialSquare.vec 0 a b)) at hp
        rw [LocSiteSums.toLattice_toPlane, T.proj_lift, LocSiteSums.toLattice_add,
          map_add] at hp
        exact hp
      have htip : (T.tip e) ∈ box T M (tb T f).1 := by
        have := box_trans hbase (tip_mem_box e)
        rwa [Nat.sub_add_cancel hM] at this
      set α : Finset (G) × Finset (EdgeOf G) := (ballUnion T M (cls T M (longB T u q) (tb T f)), cls
        T M (longB T u q) (tb T f)) with hα
      have hαm : α ∈ theCover T M (longB T u q) := Finset.mem_image_of_mem _ hf
      have hfα : tb T f ∈ α.2 := mem_cls.mpr ⟨hf, .refl⟩
      have heα : e ∈ innerBonds T α.1 := mem_innerBonds.mpr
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
      rw [← theCover_biUnion (T := T) M (longB T u q)]
      exact Finset.mem_biUnion.mpr ⟨α, hα, hf⟩

theorem polySum_zero (sym : Finset (Bool × Bool × Bool)) (b u : ℝ) (q : Config (G) n) : T.polySum
  sym (0 : PolyCoef) b u q = 0 := by
  simp [Periods.polySum]

/-- The identity of L1085 and L1096–L1103 on arbitrary periods. -/
theorem density_identity (S : StepGeometry) (hc : S.c₀ ≤ 1) (hR : 0 < S.rStar)
    {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hE : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0)
    (hlog : S.rStar * Real.log (2 / u) + 2 ≤ M) (β : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (q : Config G n) :
    Real.exp (-∑ e : EdgeOf G, β / 2 * ‖T.diff q e‖ ^ 2) =
      T.densityForm S 0 sym β u 0 (0 : ℝ) 0 (weight T S M β u) q := by
  have happ : ∀ (g : Bond 0 → Amb n) (e : Bond 0), S.apply 0 g e =
      √(1 - S.c₀) • g e := by
    intro g e
    unfold StepGeometry.apply
    rw [tsum_eq_single 0 (fun y hy => by simp [hE, hy])]
    simp [hE]
  have hdiff (e : EdgeOf G) : bondDiff (T.extend q) (T.liftBond e) = T.diff q e := by
    rw [extend_diff]
    congr 1
    exact Prod.ext (by simp [tb, Periods.liftBond, LocSiteSums.toLattice_toPlane, T.proj_lift]) rfl
  have hm : T.energy S 0 u q +
      (∑ e ∈ longB T u q, (‖T.diff q e‖ ^ 2 / 2 - S.dStar * u * ‖T.diff q e‖) +
      ∑ e, if ‖T.diff q e‖ ≤ u ∧ Off T S.rStar u (longB T u q) q e then
        (1 - S.c₀) * ‖T.diff q e‖ ^ 2 / 2 else 0) = ∑ e : EdgeOf G, ‖T.diff q e‖ ^ 2 / 2 := by
    unfold Periods.energy Periods.mask
    rw [longB, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hmask : (∀ f : Bond 0, ‖bondDiff (T.extend q) f‖ ≤
        u * Real.exp (bondDist (T.liftBond e) f / S.rStar)) ↔
        ¬ Off T S.rStar u (longB T u q) q e := by
      unfold Off
      push Not
      refine forall_congr' fun f => ⟨fun h _ => h, fun h => ?_⟩
      by_cases hf : tb T f ∈ longB T u q
      · exact h hf
      · rw [mem_longB, not_lt, ← extend_diff] at hf
        refine hf.trans (le_mul_of_one_le_right hu.le (Real.one_le_exp ?_))
        exact div_nonneg (by unfold bondDist; positivity) hR.le
    have hself : u < ‖T.diff q e‖ → Off T S.rStar u (longB T u q) q e := by
      intro h
      refine ⟨T.liftBond e, ?_, ?_⟩
      · rw [mem_longB, ← extend_diff, hdiff]; exact h
      · rw [hdiff]
        have hz : bondDist (T.liftBond e) (T.liftBond e) = 0 := by
          rcases e with ⟨x,i⟩
          fin_cases i <;> simp [Periods.liftBond, bondDist]
        change u * Real.exp (bondDist (T.liftBond e) (T.liftBond e) / S.rStar) < _
        simpa [hz] using h
    simp only [hmask]
    rw [happ, hdiff, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith), surrogate]
    rcases le_or_gt ‖T.diff q e‖ u with h | h
    · by_cases ho : Off T S.rStar u (longB T u q) q e
      · simp only [longB] at ho ⊢
        simp [h, ho, not_lt.mpr h]
        ring
      · simp only [longB] at ho ⊢
        simp [h, ho, not_lt.mpr h]
        ring
    · have ho := hself h
      simp only [longB] at ho ⊢
      simp [h, ho, not_le.mpr h]
  unfold Periods.densityForm
  rw [coverSum_weight S hR hu hlog, polySum_zero]
  simp only [RCLike.ofReal_real_eq_id, id_eq, zero_mul, Pi.zero_apply, ite_self,
    Finset.sum_const_zero, sub_zero, NormedSpace.exp_zero, mul_one, ← Real.exp_add]
  congr 1
  rw [← Finset.mul_sum]
  rw [← Finset.sum_div] at hm
  linear_combination β * hm

end identity

end SigmaModel.InitialGeneral
