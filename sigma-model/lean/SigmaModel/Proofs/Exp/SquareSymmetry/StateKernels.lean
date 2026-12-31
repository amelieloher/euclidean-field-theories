module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Spin
public import SigmaModel.Proofs.Exp.SquareSymmetry.StateGeometry
public import SigmaModel.Proofs.Exp.Translation.StateKernels

/-! The selected precision, windows and spin readouts (L1237–L1241, L1313–L1333, L1752). -/

@[expose] public section

open scoped Matrix
open Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep windowCov_reindex windowLog_reindex windowDefect_reindex)
open StepSymmetry

structure SquareData (D : StepData) (h : Code) : Prop where
  grid : ∃ A, D.g.IsRegular A
  compatible : Admitted D.g h
  sym : D.sym = Finset.univ ∨ D.sym = turnCodes
  member : h ∈ D.sym
  raw : RawLaws D.g D.O h
  avg : D.O.avg = D.g.avg
  exact : D.O.IsExact unitStep unitStep D.S.c₀

theorem SquareData.of_regular {D : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ} (hr : D.IsRegular Cl n L σ a W Kc P H k)
    (h : Code) (hh : h ∈ D.sym) : SquareData D h := by
  obtain ⟨ε,κ,C,hS,hO,hs⟩ := hr.kernels
  have ha : Admitted D.g h := by
    rcases hr.sym with he | he
    · exact Or.inr (hs he).1
    · exact Or.inl (he ▸ hh)
  have he : D.O.IsExact unitStep unitStep D.S.c₀ := by rw [hS]; exact hO.exact
  exact ⟨⟨Cl.A,hO.grid⟩,ha,hr.sym,hh,raw_laws hr h hh,hO.step.2.2.1,he⟩

theorem SquareData.lawful {D : StepData} {h : Code} (H : SquareData D h) : D.g.IsLawful := by
  obtain ⟨A,hg⟩ := H.grid
  exact hg.lawful

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}

local notation "X" => PlaneStep D F K

theorem SquareData.geometry (H : SquareData D h) : PlaneSymmetry X h :=
  ⟨H.lawful,H.compatible,rfl,rfl⟩

def pushState (g : StepGrid) (h : Code) (s : StepState n Lattice Lattice) :
    StepState n Lattice Lattice where
  B := regionMap h s.B
  m := s.m.map (markEquiv g h).toEmbedding
  V := s.V ∘ (coarseSite h).symm
  q := s.q ∘ (fineSite g h).symm

def pushChoice (g : StepGrid) (h : Code) (A : Lattice → Option Lattice) :
    Lattice → Option Lattice :=
  fun Y => (A ((coarseSite h).symm Y)).map (fineSite g h)

theorem stateV (s : StepState n Lattice Lattice) (Y : Lattice) :
    (pushState D.g h s).V (symMap h Y) = s.V Y :=
  congrArg s.V ((coarseSite h).symm_apply_apply Y)

theorem stateq (s : StepState n Lattice Lattice) (x : Lattice) :
    (pushState D.g h s).q (D.g.symSite h x) = s.q x :=
  congrArg s.q ((fineSite D.g h).symm_apply_apply x)

variable (H : SquareData D h) (s : StepState n Lattice Lattice)

local notation "s'" => pushState D.g h s
local notation "v" => fineSite D.g h
local notation "v'" => coarseSite h

theorem ker_plane : (X).ker = D.cutO := ExpTranslation.fold_plane _

include H

theorem cut_laws : RawLaws D.g (X).ker h := by
  rw [ker_plane]
  exact H.raw.cut H.compatible _

theorem kerAvg_sym (Y x : Lattice) :
    (X).ker.avg (symMap h Y) (D.g.symSite h x) = (X).ker.avg Y x := by
  rw [ker_plane]
  change D.O.avg _ _ = D.O.avg Y x
  rw [H.avg]
  obtain ⟨A,hg⟩ := H.grid
  exact avg_sym hg h H.compatible Y x

theorem kerIsoM_sym (r : RowOf Lattice ⊕ Lattice) (t : RowOf Lattice) :
    (X).ker.isoM (rowEquiv D.g h r) (coarseRow h t) =
      (Sum.elim (fun r : RowOf Lattice => sign h r.2) (fun _ => 1) r) *
        sign h t.2 * (X).ker.isoM r t := by
  rcases r with r | Y
  · exact (cut_laws (F := F) (K := K) H).isoM r t
  · rw [ker_plane]
    simp only [Sum.elim_inr,one_mul]
    exact cut_isoM_coarse H.raw H.compatible _ _ H.exact Y t

def rowSign (h : Code) (r : RowOf Lattice ⊕ Lattice) : ℝ :=
  Sum.elim (fun r => sign h r.2) (fun _ => 1) r

omit H in
theorem rowSign_sq (h : Code) (r : RowOf Lattice ⊕ Lattice) :
    rowSign h r * rowSign h r = 1 := by
  cases r <;> simp [rowSign,sign_sq]

theorem rowK_sym (r : RowOf Lattice ⊕ Lattice) (x : Lattice) :
    (X).rowK (rowEquiv D.g h r) (D.g.symSite h x) = rowSign h r * (X).rowK r x := by
  rcases r with r | Y
  · exact (cut_laws (F := F) (K := K) H).row D.S.c₀ r x
  · change -(X).ker.avg (symMap h Y) (D.g.symSite h x) = 1 * -(X).ker.avg Y x
    rw [kerAvg_sym H,one_mul]

theorem prec_sym (x y : Lattice) :
    (X).prec (D.g.symSite h x) (D.g.symSite h y) = (X).prec x y := by
  unfold StepOn.prec
  rw [ker_plane]
  obtain ⟨A,hg⟩ := H.grid
  exact gram_sym (H.raw.cut H.compatible _) hg H.compatible H.avg D.S.c₀ x y

omit H in
theorem dist_sym (g : StepGrid) (h : Code) (x y : Lattice) :
    Periods.plane.dist (g.symSite h x) (g.symSite h y) = Periods.plane.dist x y := by
  simp only [ExpReferenceWindows.plane_dist]
  change euclNorm ((symMap h y + centreShift g h) - (symMap h x + centreShift g h)) = _
  rw [add_sub_add_right_eq_sub,← sym_sub,sym_norm]

theorem covK_sym {de : DecidableEq Lattice} (B : Finset Lattice)
    (m : Finset (Mark Lattice Lattice)) (x y : Lattice) (t : ℝ) :
    @windowCov Lattice de (X).prec Periods.plane.dist
      ((X).free (regionMap h B) (marksMap X h m)) D.range t
      (D.g.symSite h x) (D.g.symSite h y) =
      @windowCov Lattice de (X).prec Periods.plane.dist ((X).free B m) D.range t x y := by
  rw [free_sym X h H.lawful H.compatible rfl rfl]
  exact @windowCov_reindex Lattice de _ _ _ _ _ v (prec_sym (F := F) (K := K) H)
    (dist_sym D.g h) x y

theorem nu_sym (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) (x : Lattice) :
    (X).nu (regionMap h B) (marksMap X h m) (D.g.symSite h x) = (X).nu B m x := by
  unfold StepOn.nu
  rw [free_sym X h H.lawful H.compatible rfl rfl]
  have hw := @windowLog_reindex Lattice (Classical.decEq Lattice)
    (X).prec Periods.plane.dist ((X).free B m) D.range v (prec_sym (F := F) (K := K) H)
    (dist_sym D.g h) x
  exact congrArg (((n : ℝ) - 1) / 2 * ·) hw

theorem parent_sym (x : Lattice) :
    (X).parent (s').V (D.g.symSite h x) = (X).parent s.V x := by
  rw [H.geometry.parent]
  congr 1
  funext Y
  exact stateV s Y

theorem coord_sym (x : Lattice) :
    (X).coord (s').V (s').q (D.g.symSite h x) = (X).coord s.V s.q x := by
  simp only [StepOn.coord,parent_sym (F := F) (K := K) H,stateq]

theorem turnSq_sym (x : Lattice) :
    (X).turnSq (s').V (s').q (D.g.symSite h x) = (X).turnSq s.V s.q x := by
  simp only [StepOn.turnSq,parent_sym (F := F) (K := K) H,stateq]

theorem mean_sym (Y : Lattice) :
    D.g.mean (fun k => ((s').q ((X).T.siteOf D.g (X).T' (symMap h Y) k) : Amb n)) =
    D.g.mean (fun k => (s.q ((X).T.siteOf D.g (X).T' Y k) : Amb n)) := by
  unfold StepGrid.mean
  rw [← Finset.sum_coe_sort D.g.block (fun k => D.g.weight k •
    ((s').q ((X).T.siteOf D.g (X).T' (symMap h Y) k) : Amb n)),
    ← Finset.sum_coe_sort D.g.block (fun k => D.g.weight k •
      (s.q ((X).T.siteOf D.g (X).T' Y k) : Amb n)),
    ← (H.geometry (F := F) (K := K)).offsetEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  change D.g.weight (D.g.symSite h k) •
      ((s').q (Periods.plane.siteOf D.g Periods.plane (symMap h Y) (D.g.symSite h k)) : Amb n) =
    D.g.weight k • (s.q (Periods.plane.siteOf D.g Periods.plane Y k) : Amb n)
  obtain ⟨A,hg⟩ := H.grid
  rw [weight_sym hg h H.compatible,siteOf_sym D.g h H.compatible,stateq]

theorem chosen_sym (A : Lattice → Option Lattice) (Y : Lattice) :
    (X).chosen (pushChoice D.g h A) (s').q (symMap h Y) = (X).chosen A s.q Y := by
  unfold StepOn.chosen
  have he : pushChoice D.g h A (symMap h Y) = (A Y).map v := by
    change (A ((coarseSite h).symm ((coarseSite h) Y))).map v = _
    rw [Equiv.symm_apply_apply]
  rw [he]
  cases A Y with
  | none =>
    simp only [Option.map_none]
    rw [mean_sym (F := F) (K := K) H]
  | some k =>
    simp only [Option.map_some]
    change ((s').q (Periods.plane.siteOf D.g Periods.plane (symMap h Y) (D.g.symSite h k)) :
      Amb n) = _
    rw [siteOf_sym D.g h H.compatible,stateq]

omit H in
theorem fine_ball (g : StepGrid) (h : Code) (x : Lattice) (r : ℝ) :
    planeBall (g.symSite h x) r = (planeBall x r).map (fineSite g h).toEmbedding := by
  ext y
  obtain ⟨y,rfl⟩ := (fineSite g h).surjective y
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  change g.symSite h y ∈ _ ↔ _
  rw [ExpReferenceWindows.mem_planeBall,ExpReferenceWindows.mem_planeBall]
  change euclNorm ((symMap h y + centreShift g h) - (symMap h x + centreShift g h)) ≤ r ↔ _
  rw [add_sub_add_right_eq_sub,← sym_sub,sym_norm]

theorem nuFree_sym (x : Lattice) :
    D.nuFree n (D.g.symSite h x) = D.nuFree n x := by
  unfold StepData.nuFree
  rw [fine_ball]
  rw [ExpTranslation.fold_plane]
  obtain ⟨A,hg⟩ := H.grid
  have hG (y z : Lattice) :
      D.cutO.gram unitStep D.S.c₀ (v y) (v z) = D.cutO.gram unitStep D.S.c₀ y z := by
    have hl : RawLaws D.g D.cutO h := H.raw.cut H.compatible _
    have hQ : D.cutO.avg = D.g.avg := H.avg
    exact gram_sym hl hg H.compatible hQ D.S.c₀ y z
  have hw := @windowLog_reindex Lattice (Classical.decEq Lattice)
    (D.cutO.gram unitStep D.S.c₀) Periods.plane.dist (planeBall x (3 * D.range + 3)) D.range
    v hG (dist_sym D.g h) x
  change ((n : ℝ) - 1) / 2 * windowLog (D.cutO.gram unitStep D.S.c₀)
    Periods.plane.dist ((planeBall x (3 * D.range + 3)).map (v).toEmbedding) D.range (v x) = _
  convert congrArg (((n : ℝ) - 1) / 2 * ·) hw using 1 <;> congr

end SigmaModel.ExpSquareSymmetry
