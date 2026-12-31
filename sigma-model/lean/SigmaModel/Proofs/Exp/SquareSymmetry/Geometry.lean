module

public import SigmaModel.Statements.Exp.Bulk
public import SigmaModel.Proofs.Exp.ReferenceWindows.Geometry

/-!
# Plane relabeling for WeightSquareSymmetry (L1092–L1093, L1471, L1752).

The square action on sites and positively based bonds. The coordinate proofs follow
the sigma-model repository's Step/InitialHalf/Covariance.lean.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ExpSquareSymmetry

theorem sym_coord (h : Bool × Bool × Bool) (x : Lattice) (i : Fin 2) :
    symMap h x i =
      if (if i = 0 then h.2.1 else h.2.2) then
        -x (if h.1 then 1 - i else i) else x (if h.1 then 1 - i else i) := by
  obtain ⟨a, b, c⟩ := h
  fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl

theorem sym_add (h : Bool × Bool × Bool) (x y : Lattice) :
    symMap h (x + y) = symMap h x + symMap h y := by
  ext i
  simp only [sym_coord, Pi.add_apply]
  split_ifs <;> ring

theorem sym_sub (h : Bool × Bool × Bool) (x y : Lattice) :
    symMap h (x - y) = symMap h x - symMap h y := by
  ext i
  simp only [sym_coord, Pi.sub_apply]
  split_ifs <;> ring

def inverseCode (h : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (h.1, if h.1 then h.2.2 else h.2.1, if h.1 then h.2.1 else h.2.2)

theorem inverse_involutive (h : Bool × Bool × Bool) :
    inverseCode (inverseCode h) = h := by
  obtain ⟨a, b, c⟩ := h
  cases a <;> rfl

theorem sym_inverse (h : Bool × Bool × Bool) (x : Lattice) :
    symMap (inverseCode h) (symMap h x) = x := by
  obtain ⟨a,b,c⟩ := h
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp [sym_coord, inverseCode]

def coarseSite (h : Bool × Bool × Bool) : Lattice ≃ Lattice :=
  ⟨symMap h, symMap (inverseCode h), sym_inverse h, fun x => by
    simpa only [inverse_involutive] using sym_inverse (inverseCode h) x⟩

def direction (h : Bool × Bool × Bool) (i : Fin 2) : Fin 2 :=
  if h.1 then 1 - i else i

def reversed (h : Bool × Bool × Bool) (i : Fin 2) : Bool :=
  if direction h i = 0 then h.2.1 else h.2.2

theorem sym_edge_formula (h : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    symEdge h e = (if reversed h e.2 then
      symMap h (Periods.plane.tip e) else symMap h e.1, direction h e.2) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨x,i⟩ := e
  fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl

theorem sym_step (h : Bool × Bool × Bool) (i : Fin 2) :
    symMap h (unitStep i) =
      if reversed h i then -unitStep (direction h i) else unitStep (direction h i) := by
  obtain ⟨a,b,c⟩ := h
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    ext j <;> fin_cases j <;> simp [sym_coord, unitStep, reversed, direction]

theorem coarse_endpoints (h : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    ((symEdge h e).1 = symMap h e.1 ∧
      Periods.plane.tip (symEdge h e) = symMap h (Periods.plane.tip e)) ∨
    ((symEdge h e).1 = symMap h (Periods.plane.tip e) ∧
      Periods.plane.tip (symEdge h e) = symMap h e.1) := by
  by_cases hr : reversed h e.2 = true
  · rw [sym_edge_formula, ite_eq_left hr]
    right
    refine ⟨rfl, ?_⟩
    change symMap h (e.1 + unitStep e.2) + unitStep (direction h e.2) = symMap h e.1
    rw [sym_add, sym_step, ite_eq_left hr]
    abel
  · rw [sym_edge_formula, ite_eq_right hr]
    left
    refine ⟨rfl, ?_⟩
    change symMap h e.1 + unitStep (direction h e.2) = symMap h (e.1 + unitStep e.2)
    rw [sym_add, sym_step, ite_eq_right hr]

theorem edge_inverse (h : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    symEdge (inverseCode h) (symEdge h e) = e := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨x,i⟩ := e
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp only [sym_edge_formula, inverseCode, direction, reversed] <;>
    simp [Periods.tip, Periods.plane, Periods.step, unitStep] <;>
    ext j <;> fin_cases j <;> simp [sym_coord, Pi.add_apply]

def coarseBond (h : Bool × Bool × Bool) : EdgeOf Lattice ≃ EdgeOf Lattice :=
  ⟨symEdge h, symEdge (inverseCode h), edge_inverse h, fun e => by
    simpa only [inverse_involutive] using edge_inverse (inverseCode h) e⟩

def centreShift (g : StepGrid) (h : Bool × Bool × Bool) : Lattice :=
  fun μ => (g.twiceCentre μ - symMap h g.twiceCentre μ) / 2

def fineSite (g : StepGrid) (h : Bool × Bool × Bool) : Lattice ≃ Lattice :=
  (coarseSite h).trans (Equiv.addRight (centreShift g h))

def fineBond (g : StepGrid) (h : Bool × Bool × Bool) : EdgeOf Lattice ≃ EdgeOf Lattice :=
  (coarseBond h).trans ((Equiv.addRight (centreShift g h)).prodCongr (Equiv.refl _))

theorem fineSite_apply (g : StepGrid) (h : Bool × Bool × Bool) (x : Lattice) :
    fineSite g h x = g.symSite h x := rfl

theorem fineBond_apply (g : StepGrid) (h : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    fineBond g h e = g.symBond h e := rfl

theorem fine_endpoints (g : StepGrid) (h : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    ((g.symBond h e).1 = g.symSite h e.1 ∧
      Periods.plane.tip (g.symBond h e) = g.symSite h (Periods.plane.tip e)) ∨
    ((g.symBond h e).1 = g.symSite h (Periods.plane.tip e) ∧
      Periods.plane.tip (g.symBond h e) = g.symSite h e.1) := by
  have ht :
      Periods.plane.tip (g.symBond h e) = Periods.plane.tip (symEdge h e) +
        centreShift g h := by
    change ((symEdge h e).1 + centreShift g h) + unitStep (symEdge h e).2 = _
    change _ = ((symEdge h e).1 + unitStep (symEdge h e).2) + centreShift g h
    abel
  rcases coarse_endpoints h e with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    exact ⟨congrArg (· + centreShift g h) ha, ht.trans (congrArg (· + centreShift g h) hb)⟩
  · right
    exact ⟨congrArg (· + centreShift g h) ha, ht.trans (congrArg (· + centreShift g h) hb)⟩

/-- Admitted symmetries of an observation grid. -/
def Admitted (g : StepGrid) (h : Bool × Bool × Bool) : Prop :=
  h ∈ turnCodes ∨ g.IsReflective

theorem twice_centre_shift (g : StepGrid) (h : Bool × Bool × Bool) :
    2 • centreShift g h = g.twiceCentre - symMap h g.twiceCentre := by
  obtain ⟨a,b,c⟩ := h
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [centreShift, StepGrid.twiceCentre, sym_coord] <;> omega

theorem twice_site (g : StepGrid) (h : Bool × Bool × Bool) (x : Lattice) :
    2 • g.symSite h x - g.twiceCentre = symMap h (2 • x - g.twiceCentre) := by
  change 2 • (symMap h x + centreShift g h) - g.twiceCentre = _
  rw [nsmul_add, twice_centre_shift, sym_sub, two_nsmul, two_nsmul, sym_add]
  abel

theorem mat_sym (g : StepGrid) (h : Bool × Bool × Bool) (ha : Admitted g h)
    (x : Lattice) : g.mat *ᵥ symMap h x = symMap h (g.mat *ᵥ x) := by
  obtain ⟨a,b,c⟩ := h
  obtain ht | hr := ha
  · cases a <;> cases b <;> cases c <;>
      simp [turnCodes] at ht
    all_goals
      ext i
      fin_cases i <;> simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sym_coord] <;> ring
  · have him := hr.1
    cases a <;> cases b <;> cases c <;>
      ext i <;> fin_cases i <;>
      simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sym_coord, him]

theorem slope_sym (g : StepGrid) (h : Bool × Bool × Bool) (ha : Admitted g h)
    (x : Lattice) : g.slope (g.symSite h x) = symMap h (g.slope x) := by
  have he : (fun μ => 2 * g.symSite h x μ - g.twiceCentre μ) =
      symMap h (fun μ => 2 * x μ - g.twiceCentre μ) := twice_site g h x
  unfold StepGrid.slope
  rw [he]
  obtain ⟨a,b,c⟩ := h
  obtain ht | hr := ha
  · cases a <;> cases b <;> cases c <;>
      simp [turnCodes] at ht
    all_goals
      ext i
      fin_cases i <;> simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sym_coord] <;> ring
  · have him := hr.1
    cases a <;> cases b <;> cases c <;> ext i <;> fin_cases i <;>
      simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sym_coord, him] <;> ring

private theorem rounded_neg (a m : ℤ) (hm : 0 < m) (hd : ¬ 2 * m ∣ a + m) :
    (-a + m) / (2 * m) = -((a + m) / (2 * m)) := by
  have h₁ := Int.emod_nonneg (a + m) (by omega : 2 * m ≠ 0)
  have h₂ := Int.emod_lt_of_pos (a + m) (by omega : 0 < 2 * m)
  have h₃ : (a + m) % (2 * m) ≠ 0 := fun h₃ => hd (Int.dvd_of_emod_eq_zero h₃)
  have h₄ := Int.mul_ediv_add_emod (a + m) (2 * m)
  have h₅ : -a + m =
      (2 * m - (a + m) % (2 * m)) + (2 * m) * (-((a + m) / (2 * m))) := by linarith
  rw [h₅, Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  ring

theorem index_sym {g : StepGrid} (hg : g.IsLawful) (h : Bool × Bool × Bool)
    (ha : Admitted g h) (x : Lattice) : g.index (g.symSite h x) = symMap h (g.index x) := by
  have hm : 0 < (g.side : ℤ)^2 := by have := hg.side_pos; positivity
  ext i
  unfold StepGrid.index
  rw [slope_sym g h ha]
  simp only [sym_coord]
  split_ifs <;> first | rfl | exact rounded_neg _ _ hm (hg.no_tie x _)

theorem sym_norm (h : Bool × Bool × Bool) (x : Lattice) :
    euclNorm (symMap h x) = euclNorm x := by
  obtain ⟨a,b,c⟩ := h
  cases a <;> cases b <;> cases c <;>
    simp [euclNorm, sym_coord, add_comm]

theorem coarse_ball (h : Bool × Bool × Bool) (x : Lattice) (r : ℝ) :
    planeBall (symMap h x) r = (planeBall x r).image (symMap h) := by
  classical
  ext y
  obtain ⟨z, hz⟩ := (coarseSite h).surjective y
  change symMap h z = y at hz
  subst y
  rw [ExpReferenceWindows.mem_planeBall, ← sym_sub, sym_norm]
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  simp only [Finset.mem_image, hi.eq_iff, exists_eq_right]
  exact (ExpReferenceWindows.mem_planeBall _ _ _).symm

theorem wide_sym (g : StepGrid) (h : Bool × Bool × Bool) (M : ℕ) (r : ℝ)
    (P : Finset Lattice) :
    wide g Periods.plane M r (P.image (symMap h)) =
      (wide g Periods.plane M r P).image (symMap h) := by
  classical
  have he : (⇑(Periods.plane.proj) : Lattice → Lattice) = id := rfl
  have hl (x : Lattice) : Periods.plane.lift x = x := rfl
  simp only [wide, he, hl, Finset.image_id, Finset.biUnion_image, Finset.image_biUnion,
    coarse_ball]
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_image]

theorem siteOf_sym (g : StepGrid) (h : Bool × Bool × Bool) (ha : Admitted g h)
    (Y k : Lattice) :
    Periods.plane.siteOf g Periods.plane (symMap h Y) (g.symSite h k) =
      g.symSite h (Periods.plane.siteOf g Periods.plane Y k) := by
  change g.mat *ᵥ symMap h Y + (symMap h k + centreShift g h) =
    symMap h (g.mat *ᵥ Y + k) + centreShift g h
  rw [mat_sym g h ha, sym_add, add_assoc]

theorem weight_sym {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (h : Bool × Bool × Bool) (ha : Admitted g h) (k : Lattice) :
    g.weight (g.symSite h k) = g.weight k := by
  have hq : g.index (g.symSite h k) = 0 ↔ g.index k = 0 := by
    rw [index_sym hg.lawful h ha]
    have hzero : symMap h 0 = 0 := by ext i; simp [sym_coord]
    nth_rw 1 [← hzero]
    exact (coarseSite h).injective.eq_iff
  unfold StepGrid.weight StepGrid.rawWeight
  rw [if_congr hq rfl rfl]
  split_ifs
  · simp only [StepGrid.coord, slope_sym g h ha, sym_coord]
    obtain ⟨a,b,c⟩ := h
    cases a <;> cases b <;> cases c <;>
      simp [hg.bump.even, neg_div, mul_comm]
  · rfl

theorem labelEquiv (g : StepGrid) (h : Bool × Bool × Bool) :
    Function.Bijective (symLabel g h) := by
  classical
  let f := StepLabel.map (fineSite g h).symm (fineBond g h).symm
    (coarseSite h).symm (coarseBond h).symm
  have hl : Function.LeftInverse f (symLabel g h) := by
    intro l
    change f (StepLabel.map (fineSite g h) (fineBond g h) (coarseSite h) (coarseBond h) l) = l
    cases l with
    | prof a => cases a <;> simp [f, StepLabel.map]
    | old P J => simp [f, StepLabel.map, Finset.image_image, Function.comp_def]
    | term κ o P r => simp [f, StepLabel.map, Finset.image_image, Function.comp_def]
    | _ => simp [f, StepLabel.map]
  have hr : Function.RightInverse f (symLabel g h) := by
    intro l
    change StepLabel.map (fineSite g h) (fineBond g h) (coarseSite h) (coarseBond h) (f l) = l
    cases l with
    | prof a => cases a <;> simp [f, StepLabel.map]
    | old P J => simp [f, StepLabel.map, Finset.image_image, Function.comp_def]
    | term κ o P r => simp [f, StepLabel.map, Finset.image_image, Function.comp_def]
    | _ => simp [f, StepLabel.map]
  exact ⟨hl.injective, hr.surjective⟩

open Classical

-- Use classical equality for the finite images in the label formulas.
noncomputable local instance : DecidableEq Lattice := Classical.decEq _
noncomputable local instance : DecidableEq (EdgeOf Lattice) :=
  Classical.decEq _

private theorem mem_image_eq {α β : Type} [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (S : Finset α) (x : α) :
    f x ∈ S.image f ↔ x ∈ S := by
  simp [hf.eq_iff]

private theorem image_surj {α β : Type} [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    Function.Surjective (fun S : Finset α => S.image f) := by
  intro S
  refine ⟨S.image f.symm, ?_⟩
  simp [Finset.image_image, Function.comp_def]

theorem sites_image (g : StepGrid) (h : Bool × Bool × Bool) (J : Finset (EdgeOf Lattice)) :
    Periods.plane.sites (J.image (g.symBond h)) =
      (Periods.plane.sites J).image (g.symSite h) := by
  ext x
  simp only [Periods.sites, Finset.image_union, Finset.image_image, Finset.mem_union,
    Finset.mem_image, Function.comp_apply]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · rcases fine_endpoints g h e with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Or.inl ⟨e, he, ha.symm⟩
      · exact Or.inr ⟨e, he, ha.symm⟩
    · rcases fine_endpoints g h e with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact Or.inr ⟨e, he, hb.symm⟩
      · exact Or.inl ⟨e, he, hb.symm⟩
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · rcases fine_endpoints g h e with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact Or.inl ⟨e, he, ha⟩
      · exact Or.inr ⟨e, he, hb⟩
    · rcases fine_endpoints g h e with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact Or.inr ⟨e, he, hb⟩
      · exact Or.inl ⟨e, he, ha⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
  (X : StepOn 𝕜 n Lattice Lattice) (h : Bool × Bool × Bool)

private theorem valid_map_forward
    (v : Lattice ≃ Lattice) (b : EdgeOf Lattice ≃ EdgeOf Lattice)
    (v' : Lattice ≃ Lattice) (b' : EdgeOf Lattice ≃ EdgeOf Lattice)
    (hs : ∀ J : Finset (EdgeOf Lattice),
      X.T.sites (J.image b) = (X.T.sites J).image v)
    (C : Finset (StepLabel Lattice Lattice)) (hc : X.ValidSel C)
    (hinj : Function.Injective (StepLabel.map v b v' b')) :
    X.ValidSel (C.image (StepLabel.map v b v' b')) := by
  let f := StepLabel.map v b v' b'
  have m (l) : f l ∈ C.image f ↔ l ∈ C := mem_image_eq f hinj C l
  have old_mem (P : Finset Lattice) (J : Finset (EdgeOf Lattice)) :
      StepLabel.old (P.image v) (J.image b) ∈ C.image f ↔ StepLabel.old P J ∈ C :=
    by
      have he : f (.old P J) = .old (P.image v) (J.image b) := by
        simp only [f, StepLabel.map, StepLabel.old.injEq]
        exact ⟨True.intro, by congr; exact Subsingleton.elim _ _⟩
      rw [← he]
      exact m (.old P J)
  have fine_mem (e : EdgeOf Lattice) (d : Bool) :
      StepLabel.fineMark (b e) d ∈ C.image f ↔ StepLabel.fineMark e d ∈ C :=
    m (.fineMark e d)
  change X.ValidSel (C.image f)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨e,rfl⟩ := b.surjective e
    simpa only [fine_mem] using hc.declared e
  · intro P J hPJ
    obtain ⟨P,rfl⟩ := image_surj v P
    obtain ⟨J,rfl⟩ := image_surj b J
    obtain ⟨hj,hp⟩ := hc.old P J ((old_mem P J).1 hPJ)
    refine ⟨hj.image _, ?_⟩
    change X.T.sites (J.image b) ⊆ P.image v
    rw [hs]
    exact Finset.image_subset_image hp
  · intro P J P' J' hp hp' hn
    obtain ⟨P,rfl⟩ := image_surj v P
    obtain ⟨P',rfl⟩ := image_surj v P'
    obtain ⟨J,rfl⟩ := image_surj b J
    obtain ⟨J',rfl⟩ := image_surj b J'
    have hd := hc.disjoint P J P' J' ((old_mem _ _).1 hp) ((old_mem _ _).1 hp')
      (fun he => hn (congrArg (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
        (p.1.image v, p.2.image b)) he))
    rw [Finset.disjoint_left] at hd ⊢
    intro y hy hy'
    obtain ⟨x,rfl⟩ := v.surjective y
    exact hd ((mem_image_eq v v.injective P x).1 hy)
      ((mem_image_eq v v.injective P' x).1 hy')
  · intro e
    obtain ⟨e,rfl⟩ := b.surjective e
    rw [fine_mem, hc.assigned]
    constructor
    · rintro ⟨P,J,hPJ,he⟩
      exact ⟨_, _, (old_mem P J).2 hPJ, Finset.mem_image_of_mem _ he⟩
    · rintro ⟨P,J,hPJ,he⟩
      obtain ⟨P,rfl⟩ := image_surj v P
      obtain ⟨J,rfl⟩ := image_surj b J
      exact ⟨_, _, (old_mem P J).1 hPJ, (mem_image_eq b b.injective J e).1 he⟩
  · intro k o P r r' hr hr'
    obtain ⟨o,rfl⟩ := v'.surjective o
    obtain ⟨P,rfl⟩ := image_surj v' P
    exact hc.power k o P r r' ((m (.term k o P r)).1 hr) ((m (.term k o P r')).1 hr')

theorem valid_sym (hT : X.T = Periods.plane) (C : Finset (StepLabel Lattice Lattice)) :
    X.ValidSel (C.image (symLabel X.g h)) ↔ X.ValidSel C := by
  let v := fineSite X.g h
  let b := fineBond X.g h
  let v' := coarseSite h
  let b' := coarseBond h
  let f := StepLabel.map v b v' b'
  let f' := StepLabel.map v.symm b.symm v'.symm b'.symm
  have hs (J : Finset (EdgeOf Lattice)) :
      X.T.sites (J.image b) = (X.T.sites J).image v := by
    rw [hT]
    exact sites_image X.g h J
  have hleft (l : StepLabel Lattice Lattice) : f' (f l) = l := by
    cases l with
    | prof a => cases a <;> simp [f, f', StepLabel.map]
    | old P J => simp [f, f', StepLabel.map, Finset.image_image, Function.comp_def]
    | term k o P r => simp [f, f', StepLabel.map, Finset.image_image, Function.comp_def]
    | _ => simp [f, f', StepLabel.map]
  have hright (l : StepLabel Lattice Lattice) : f (f' l) = l := by
    cases l with
    | prof a => cases a <;> simp [f, f', StepLabel.map]
    | old P J => simp [f, f', StepLabel.map, Finset.image_image, Function.comp_def]
    | term k o P r => simp [f, f', StepLabel.map, Finset.image_image, Function.comp_def]
    | _ => simp [f, f', StepLabel.map]
  change X.ValidSel (C.image f) ↔ X.ValidSel C
  refine ⟨fun hc => ?_, fun hc => valid_map_forward X v b v' b' hs C hc
    (Function.LeftInverse.injective hleft)⟩
  have hs' (J : Finset (EdgeOf Lattice)) :
      X.T.sites (J.image b.symm) = (X.T.sites J).image v.symm := by
    have ht := congrArg (fun P : Finset Lattice => P.image v.symm) (hs (J.image b.symm))
    simpa [Finset.image_image, Function.comp_def] using ht.symm
  have hc' := valid_map_forward X v.symm b.symm v'.symm b'.symm hs' (C.image f) hc
    (Function.LeftInverse.injective hright)
  have he : (C.image f).image f' = C := by
    rw [Finset.image_image, show f' ∘ f = id from funext hleft, Finset.image_id]
  rwa [he] at hc'

theorem place_sym (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane)
    (hg : X.g.IsLawful) (ha : Admitted X.g h) (l : StepLabel Lattice Lattice) :
    X.place (symLabel X.g h l) = (X.place l).image (symMap h) := by
  have hb (x : Lattice) :
      Periods.plane.blockOf X.g Periods.plane (X.g.symSite h x) =
        symMap h (Periods.plane.blockOf X.g Periods.plane x) := index_sym hg h ha x
  have he (e : EdgeOf Lattice) :
      {Periods.plane.blockOf X.g Periods.plane (X.g.symBond h e).1,
        Periods.plane.blockOf X.g Periods.plane (Periods.plane.tip (X.g.symBond h e))} =
      ({Periods.plane.blockOf X.g Periods.plane e.1,
        Periods.plane.blockOf X.g Periods.plane (Periods.plane.tip e)} : Finset Lattice).image
          (symMap h) := by
    rw [Finset.image_insert, Finset.image_singleton]
    rcases fine_endpoints X.g h e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂,hb,hb]
    · rw [h₁,h₂,hb,hb]
      ext x
      simp [or_comm]
  have hf (e : EdgeOf Lattice) :
      {(symEdge h e).1, Periods.plane.tip (symEdge h e)} =
        ({e.1, Periods.plane.tip e} : Finset Lattice).image (symMap h) := by
    rw [Finset.image_insert, Finset.image_singleton]
    rcases coarse_endpoints h e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂]
      ext x
      simp [or_comm]
  have hz : symMap h 0 = 0 := by ext i; simp [sym_coord]
  cases l with
  | old P J =>
    simp only [symLabel, StepLabel.map, StepOn.place, hT, hT', Finset.image_eq_empty]
    split_ifs with hp
    · simp [hz]
    · simp only [blocksOf, Finset.image_image, Function.comp_def, hb]
  | prof a =>
    cases a <;> simp only [symLabel, StepLabel.map, Sum.map_inl, Sum.map_inr,
      StepOn.place, hT, hT', he, Finset.image_singleton]
  | _ =>
    simp only [symLabel, StepLabel.map, StepOn.place, hT, hT', he, hf,
      Finset.image_insert, Finset.image_singleton]

theorem supp_sym (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane)
    (hg : X.g.IsLawful) (ha : Admitted X.g h) (l : StepLabel Lattice Lattice) :
    X.supp (symLabel X.g h l) = (X.supp l).image (symMap h) := by
  have hm : (symLabel X.g h l).IsMark ↔ l.IsMark := by cases l <;> rfl
  unfold StepOn.supp
  rw [if_congr hm rfl rfl, place_sym X h hT hT' hg ha, hT']
  convert wide_sym X.g h X.M (if l.IsMark then 50 else 20) (X.place l) using 1 <;>
    congr <;> exact Subsingleton.elim _ _

theorem anchor_sym (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane)
    (hg : X.g.IsLawful) (ha : Admitted X.g h) (l : StepLabel Lattice Lattice) (o : Lattice) :
    X.anchor (symLabel X.g h l) (symMap h o) = X.anchor l o := by
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  have hb (x : Lattice) :
      Periods.plane.blockOf X.g Periods.plane (X.g.symSite h x) =
        symMap h (Periods.plane.blockOf X.g Periods.plane x) := index_sym hg h ha x
  have he (e : EdgeOf Lattice) :
      endWeight X.g Periods.plane Periods.plane (X.g.symBond h e) (symMap h o) =
      endWeight X.g Periods.plane Periods.plane e o := by
    unfold endWeight
    rcases fine_endpoints X.g h e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [h₁,h₂,hb,hi.eq_iff]
    · simp [h₁,h₂,hb,hi.eq_iff,add_comm]
  have hf (e : EdgeOf Lattice) :
      coarseEndWeight Periods.plane (symEdge h e) (symMap h o) =
      coarseEndWeight Periods.plane e o := by
    unfold coarseEndWeight
    rcases coarse_endpoints h e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [h₁,h₂,hi.eq_iff]
    · simp [h₁,h₂,hi.eq_iff,add_comm]
  cases l with
  | old P J =>
    have hp := place_sym X h hT hT' hg ha (.old P J)
    change (if symMap h o ∈ X.place (symLabel X.g h (.old P J)) then
      ((X.place (symLabel X.g h (.old P J))).card : ℝ)⁻¹ else 0) =
      (if o ∈ X.place (.old P J) then ((X.place (.old P J)).card : ℝ)⁻¹ else 0)
    rw [hp, Finset.card_image_of_injective _ hi]
    simp only [Finset.mem_image, hi.eq_iff, exists_eq_right]
  | prof a =>
    cases a <;> simp only [symLabel, StepLabel.map, Sum.map_inl, Sum.map_inr,
      StepOn.anchor, hT, hT', he, hi.eq_iff]
  | _ => simp only [symLabel, StepLabel.map, StepOn.anchor, hT, hT', he, hf, hi.eq_iff]

end SigmaModel.ExpSquareSymmetry
