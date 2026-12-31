module

public import SigmaModel.Proofs.Exp.LargeStep.ReflectionGeometry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Reflected matrix entries for Margins (L1347–L1350, L1405)
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.Margins

private theorem fold_reindex {X X' Y Y' : Type*} (l l' : X' → X) (p : Y → Y')
    (A : X → Y → ℝ) (x x' : X') (y y' : Y') (f : Y ≃ Y) (c : ℝ)
    (hp : ∀ z, p (f z) = y' ↔ p z = y)
    (hA : ∀ z, p z = y → A (l' x') (f z) = c * A (l x) z) :
    foldKernel l' p A x' y' = c * foldKernel l p A x y := by
  let e : {z // p z = y} ≃ {z // p z = y'} :=
    { toFun z := ⟨f z, (hp z).2 z.2⟩
      invFun z := ⟨f.symm z, (hp _).1 (by simpa only [Equiv.apply_symm_apply] using z.2)⟩
      left_inv z := Subtype.ext (f.symm_apply_apply z)
      right_inv z := Subtype.ext (f.apply_symm_apply z) }
  unfold foldKernel
  rw [← e.tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun z => hA z z.2

def liftEdge {G : Type} [AddCommGroup G] (T : Periods G) (e : EdgeOf G) : EdgeOf Lattice :=
  (T.lift e.1, e.2)

def projEdge {G : Type} [AddCommGroup G] (T : Periods G) (e : EdgeOf Lattice) : EdgeOf G :=
  (T.proj e.1, e.2)

theorem reflect_edge_lift {G : Type} [AddCommGroup G] (T : Periods G) (c : Lattice)
    (e : EdgeOf G) :
    ∃ p : Lattice, T.proj p = 0 ∧
      liftEdge (reflectPeriods T c) (halfEdge (T.proj c) T.step e) =
        halfEdge (c + p) unitStep (liftEdge T e) := by
  let p := (reflectPeriods T c).lift ((halfEdge (T.proj c) T.step e).1) -
    (c - T.lift e.1 - unitStep e.2)
  refine ⟨p, ?_, Prod.ext ?_ rfl⟩
  · dsimp [p]
    rw [map_sub, show T.proj ((reflectPeriods T c).lift ((halfEdge (T.proj c) T.step e).1)) =
      (halfEdge (T.proj c) T.step e).1 from (reflectPeriods T c).proj_lift _]
    simp [halfEdge, map_sub, T.proj_lift, Periods.step]
  · change (reflectPeriods T c).lift ((halfEdge (T.proj c) T.step e).1) =
      c + p - T.lift e.1 - unitStep e.2
    dsimp [p]
    abel

private theorem proj_halfEdge {G : Type} [AddCommGroup G] (T : Periods G)
    (c p : Lattice) (hp : T.proj p = 0) (e : EdgeOf Lattice) :
    projEdge T (halfEdge (c + p) unitStep e) =
      halfEdge (T.proj c) T.step (projEdge T e) := by
  apply Prod.ext
  · simp [projEdge, halfEdge, Periods.step, map_add, map_sub, hp]
  · rfl

theorem fold_root_half {G : Type} [AddCommGroup G] (T : Periods G) (c : Lattice)
    {A : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hA : ∀ c e f, A (halfEdge c unitStep e) (halfEdge c unitStep f) = A e f)
    (e f : EdgeOf G) :
    foldKernel (liftEdge (reflectPeriods T c)) (projEdge T) A
      (halfEdge (T.proj c) T.step e) (halfEdge (T.proj c) T.step f) =
        foldKernel (liftEdge T) (projEdge T) A e f := by
  obtain ⟨p, hp, hl⟩ := reflect_edge_lift T c e
  rw [← one_mul (foldKernel (liftEdge T) (projEdge T) A e f)]
  apply fold_reindex _ _ _ _ _ _ _ _ (halfEdge (c + p) unitStep) 1
  · intro z
    rw [proj_halfEdge T c p hp, Equiv.apply_eq_iff_eq]
  · intro z _
    rw [hl, hA, one_mul]

private theorem avg_half {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (x Y : Lattice) :
    g.avg (-Y) (halfSite g.twiceCentre x) = g.avg Y x := by
  have hw (z : Lattice) : g.weight (g.turn z) = g.weight z := by
    unfold StepGrid.weight
    rw [hg.lawful.rawWeight_turn hg.bump]
  have h (z : Lattice) : halfSite g.twiceCentre z = g.turn (g.turn z) := by
    funext i
    fin_cases i <;> simp [halfSite, StepGrid.twiceCentre, StepGrid.turn, quarterTurn,
      Matrix.vecHead, Matrix.vecTail] <;> ring
  unfold StepGrid.avg
  rw [Matrix.mulVec_neg, show halfSite g.twiceCentre x - -(g.mat *ᵥ Y) =
    halfSite g.twiceCentre (x - g.mat *ᵥ Y) by
      change g.twiceCentre - x - -(g.mat *ᵥ Y) = g.twiceCentre - (x - g.mat *ᵥ Y)
      abel, h, hw, hw]

theorem fold_avg_half {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (x : G) (Y : G') :
    foldKernel (reflectPeriods T' 0).lift T.proj g.avg (-Y)
      (halfSite (T.proj g.twiceCentre) x) = foldKernel T'.lift T.proj g.avg Y x := by
  rw [← one_mul (foldKernel T'.lift T.proj g.avg Y x)]
  apply fold_reindex _ _ _ _ _ _ _ _ (halfSite g.twiceCentre) 1
  · intro z
    change T.proj (g.twiceCentre - z) = T.proj g.twiceCentre - x ↔ T.proj z = x
    rw [map_sub, sub_right_inj]
  · intro z _
    rw [reflect_coarse_lift, avg_half hg, one_mul]

private theorem coarsePlace_half_c (g : StepGrid) (c : Lattice) (f : EdgeOf Lattice) :
    g.coarsePlace (halfEdge c unitStep f) =
      2 • (g.twiceCentre + g.mat *ᵥ c) - g.coarsePlace f := by
  funext i
  simp only [StepGrid.coarsePlace, edgePlace_half, Matrix.mulVec_sub, two_nsmul,
    Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]
  ring

theorem cut_root'_half_all {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    {β : EdgeCoef} (hO : O.root' = edgeKer β) (hβ : β.IsTurnInvariant)
    (c : Lattice) (e f : EdgeOf Lattice) :
    (O.cut g s).root' (halfEdge c unitStep e) (halfEdge c unitStep f) =
      (O.cut g s).root' e f := by
  have h : placeDist (g.coarsePlace (halfEdge c unitStep e))
      (g.coarsePlace (halfEdge c unitStep f)) =
      placeDist (g.coarsePlace e) (g.coarsePlace f) := by
    rw [coarsePlace_half_c, coarsePlace_half_c]
    unfold placeDist
    rw [show (2 • (g.twiceCentre + g.mat *ᵥ c) - g.coarsePlace e) -
      (2 • (g.twiceCentre + g.mat *ᵥ c) - g.coarsePlace f) =
      -(g.coarsePlace e - g.coarsePlace f) by abel, ObsTorus.euclNorm_neg]
  simp only [StepOps.cut, h, hO, root_half hβ]

private theorem cut_isoM_shift {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    (h : O.IsCovariant g) (Z : Lattice) (i j : Fin 2) (e f : EdgeOf Lattice) :
    (O.cut g s).isoM (Sum.inl (i, (e.1 + g.mat *ᵥ Z, e.2))) (j, (f.1 + Z, f.2)) =
      (O.cut g s).isoM (.inl (i,e)) (j,f) := by
  have he : edgePlace (e.1 + g.mat *ᵥ Z, e.2) = edgePlace e + 2 • (g.mat *ᵥ Z) := by
    funext i
    simp [edgePlace]
    ring
  have hf : g.coarsePlace (f.1 + Z, f.2) = g.coarsePlace f + 2 • (g.mat *ᵥ Z) := by
    have h' : edgePlace (f.1 + Z, f.2) = edgePlace f + 2 • Z := by
      funext i
      simp [edgePlace]
      ring
    funext i
    simp only [StepGrid.coarsePlace, h', Matrix.mulVec_add, Pi.add_apply, two_nsmul]
    ring
  have hd : placeDist (edgePlace e + 2 • (g.mat *ᵥ Z))
      (g.coarsePlace f + 2 • (g.mat *ᵥ Z)) = placeDist (edgePlace e) (g.coarsePlace f) := by
    simp only [placeDist, add_sub_add_right_eq_sub]
  simp only [StepOps.cut, Sum.elim_inl, he, hf, hd, h.isoM_shift Z i e.1 e.2 (j,f)]
  by_cases hb : placeDist (edgePlace e) (g.coarsePlace f) ≤ s <;> simp [hb]

private theorem halfEdge_add (c p : Lattice) (e : EdgeOf Lattice) :
    halfEdge (c + p) unitStep e = ((halfEdge c unitStep e).1 + p, e.2) := by
  apply Prod.ext
  · change c + p - e.1 - unitStep e.2 = c - e.1 - unitStep e.2 + p
    abel
  · rfl

theorem fold_isoM_fine_half {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') {g : StepGrid} {O : StepOps Lattice Lattice} {s : ℝ}
    (hc : T.IsCoarse g T') (h : O.IsCovariant g) (i j : Fin 2) (e : EdgeOf G) (f : EdgeOf G') :
    foldKernel (fun e : EdgeOf G => liftEdge (reflectPeriods T g.twiceCentre) e)
      (projEdge T') (fun e f => (O.cut g s).isoM (.inl (i,e)) (j,f))
      (halfEdge (T.proj g.twiceCentre) T.step e) (halfEdge 0 T'.step f) =
    foldKernel (liftEdge T) (projEdge T')
      (fun e f => (O.cut g s).isoM (.inl (i,e)) (j,f)) e f := by
  obtain ⟨p, hp, hl⟩ := reflect_edge_lift T g.twiceCentre e
  obtain ⟨Z, hZ, rfl⟩ := (hc p).mp hp
  rw [← one_mul (foldKernel (liftEdge T) (projEdge T')
    (fun e f => (O.cut g s).isoM (.inl (i,e)) (j,f)) e f)]
  apply fold_reindex _ _ _ _ _ _ _ _ (halfEdge (0 + Z) unitStep) 1
  · intro z
    rw [proj_halfEdge T' 0 Z hZ, map_zero, Equiv.apply_eq_iff_eq]
  · intro z _
    rw [hl, halfEdge_add g.twiceCentre, halfEdge_add 0]
    change (O.cut g s).isoM (.inl (i, ((halfEdge g.twiceCentre unitStep (liftEdge T e)).1 +
      g.mat *ᵥ Z, (halfEdge g.twiceCentre unitStep (liftEdge T e)).2)))
      (j, ((halfEdge 0 unitStep z).1 + Z, (halfEdge 0 unitStep z).2)) = _
    rw [cut_isoM_shift h, cut_isoM_fine_half h, one_mul]

theorem fold_isoM_coarse_half {G' : Type} [AddCommGroup G'] (T' : Periods G')
    {g : StepGrid} {O : StepOps Lattice Lattice} {s κ : ℝ} {β : EdgeCoef}
    (h : O.IsExact unitStep unitStep κ) (hO : O.root' = edgeKer β)
    (hβ : β.IsTurnInvariant) (Y : G') (j : Fin 2) (f : EdgeOf G') :
    foldKernel (reflectPeriods T' 0).lift (projEdge T')
      (fun Y f => (O.cut g s).isoM (.inr Y) (j,f)) (-Y) (halfEdge 0 T'.step f) =
    -(foldKernel T'.lift (projEdge T')
      (fun Y f => (O.cut g s).isoM (.inr Y) (j,f)) Y f) := by
  rw [← neg_one_mul (foldKernel T'.lift (projEdge T')
    (fun Y f => (O.cut g s).isoM (.inr Y) (j,f)) Y f)]
  apply fold_reindex _ _ _ _ _ _ _ _ (halfEdge 0 unitStep) (-1)
  · intro z
    have hz := proj_halfEdge T' 0 0 (map_zero _) z
    rw [add_zero, map_zero] at hz
    rw [hz, Equiv.apply_eq_iff_eq]
  · intro z _
    rw [reflect_coarse_lift, cut_isoM_coarse_half h hO hβ, neg_one_mul]

end SigmaModel.Margins
