module

public import SigmaModel.Proofs.Exp.LargeStep.MatrixSymmetry
public import SigmaModel.Proofs.Exp.LargeStep.PlaceSymmetry
public import SigmaModel.Proofs.Exp.LargeStep.EnergySymmetry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# The reflected affine field and its mean (Margins, L1386–L1394)
-/

public section

open scoped Matrix

namespace SigmaModel.Margins

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem mean_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (q : Config G n) (Y : G') :
    X.g.mean (fun k => ((q ((siteTurn X).symm
      ((reflected X).T.siteOf X.g (reflected X).T' (-Y) k))) : Amb n)) =
    X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
  classical
  let e := finsetEquiv (halfSite X.g.twiceCentre) (half_block X hg.lawful)
  unfold StepGrid.mean
  rw [← Finset.sum_coe_sort X.g.block (fun k => X.g.weight k •
    (q ((siteTurn X).symm ((reflected X).T.siteOf X.g (reflected X).T' (-Y) k)) : Amb n)),
    ← Finset.sum_coe_sort X.g.block (fun k => X.g.weight k •
      (q (X.T.siteOf X.g X.T' Y k) : Amb n))]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  have h (z : Lattice) : halfSite X.g.twiceCentre z = X.g.turn (X.g.turn z) := by
    funext i
    fin_cases i <;> simp [halfSite, StepGrid.twiceCentre, StepGrid.turn, quarterTurn,
      Matrix.vecHead, Matrix.vecTail] <;> ring
  have hw (z : Lattice) : X.g.weight (halfSite X.g.twiceCentre z) = X.g.weight z := by
    unfold StepGrid.weight
    rw [h, hg.lawful.rawWeight_turn hg.bump, hg.lawful.rawWeight_turn hg.bump]
  change X.g.weight (halfSite X.g.twiceCentre k) •
      (q ((siteTurn X).symm ((reflected X).T.siteOf X.g (reflected X).T' (-Y)
        (halfSite X.g.twiceCentre k))) : Amb n) = _
  rw [hw, reflect_siteOf X, Equiv.symm_apply_apply]

private theorem chosen_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A) (q : Config G n) (Y : G') :
    (reflected X).chosen (fun _ => none) (fun x => q ((siteTurn X).symm x)) (-Y) =
      X.chosen (fun _ => none) q Y := by
  unfold StepOn.chosen
  simp only [show (reflected X).g = X.g from rfl]
  rw [mean_turn X hg]

private theorem parentFun_turn (hg : X.g.IsLawful) (s : StepState n G G') :
    (reflected X).parent (turnState X s).V =
      fun x => X.parent s.V ((siteTurn X).symm x) := by
  funext x
  obtain ⟨y,rfl⟩ := (siteTurn X).surjective x
  rw [reflect_parent X hg, Equiv.symm_apply_apply]

private noncomputable def quadTurn (B : Finset G') (q : Config G n) (V : Config G' n) :=
  (reflected X).quad (B.map (Equiv.neg G').toEmbedding)
    (fun x => q ((siteTurn X).symm x)) (fun Y => V (-Y))

private noncomputable def fineEquiv (hg : X.g.IsLawful) (B : Finset G') :=
  finsetEquiv (edgeTurn X) (edges_turn X hg B)

private noncomputable def coarseEquiv (B : Finset G') :=
  finsetEquiv (coarseEdgeTurn X.T') (coarse_edges_turn X B)

private noncomputable def blockEquiv (B : Finset G') :=
  finsetEquiv (Equiv.neg G') (S := B) (T := B.map (Equiv.neg G').toEmbedding)
    (by intro y; simp)

private theorem quadX_turn {β : EdgeCoef} (hg : X.g.IsLawful) (hO : X.O.root = edgeKer β)
    (hβ : β.IsTurnInvariant) (B : Finset G') (q : Config G n) (V : Config G' n)
    (i : Fin 2) (e : X.edges B) :
    (quadTurn X B q V).X (i,fineEquiv X hg B e) = -(X.quad B q V).X (i,e) := by
  apply energy_x_turn (X.quad B q V) (quadTurn X B q V) (fineEquiv X hg B)
  · simp only [quadTurn, StepOn.quad, StepOn.energyIn, reflected]
  · intro e f
    dsimp only [quadTurn, StepOn.quad, StepOn.energyIn, fineEquiv, finsetEquiv]
    exact ker_root_turn X hO hβ e f
  · intro e
    dsimp only [quadTurn, StepOn.quad, StepOn.energyIn, fineEquiv, finsetEquiv]
    exact reflect_diff X q e

private theorem quadZeta_turn {β : EdgeCoef} (hO : X.O.root' = edgeKer β)
    (hβ : β.IsTurnInvariant) (B : Finset G') (q : Config G n) (V : Config G' n)
    (j : Fin 2) (f : X.T'.bondsIn B) :
    (quadTurn X B q V).ζ (j,coarseEquiv X B f) = -(X.quad B q V).ζ (j,f) := by
  apply energy_zeta_turn (X.quad B q V) (quadTurn X B q V) (coarseEquiv X B)
  · simp only [quadTurn, StepOn.quad, StepOn.energyIn, reflected]
  · simp only [StepOn.quad, StepOn.energyIn]
  · simp only [quadTurn, StepOn.quad, StepOn.energyIn]
  · intro f
    simp only [StepOn.quad, StepOn.energyIn, Bool.false_eq_true, ite_false]
  · intro f
    simp only [quadTurn, StepOn.quad, StepOn.energyIn, Bool.false_eq_true, ite_false]
  · intro e f
    dsimp only [quadTurn, StepOn.quad, StepOn.energyIn, coarseEquiv, finsetEquiv]
    exact ker_root'_turn X hO hβ e f
  · intro e
    dsimp only [quadTurn, StepOn.quad, StepOn.energyIn, coarseEquiv, finsetEquiv]
    exact coarse_reflect_diff X V e

private theorem quadZw_fine_turn {β : EdgeCoef} (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hM : X.O.IsCovariant X.g)
    (hO : X.O.root' = edgeKer β) (hβ : β.IsTurnInvariant)
    (B : Finset G') (q : Config G n) (V : Config G' n) (i : Fin 2) (e : X.edges B) :
    (quadTurn X B q V).zw (.inl (i,fineEquiv X hg B e)) =
      -(X.quad B q V).zw (.inl (i,e)) := by
  apply energy_zw_fine_turn (X.quad B q V) (quadTurn X B q V) (fineEquiv X hg B) (coarseEquiv X B)
  · intro i j e f
    dsimp only [quadTurn, StepOn.quad, StepOn.energyIn, fineEquiv, coarseEquiv,
      finsetEquiv, Sum.map, Prod.map, id]
    exact ker_isoM_fine_turn X hc hM i j e f
  · exact quadZeta_turn X hO hβ B q V

private theorem quadZw_coarse_turn {β : EdgeCoef}
    (hO : X.O.root' = edgeKer β) (hβ : β.IsTurnInvariant)
    (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (B : Finset G') (q : Config G n) (V : Config G' n) (y : B) :
    (quadTurn X B q V).zw (.inr (blockEquiv B y)) = (X.quad B q V).zw (.inr y) := by
  apply energy_zw_coarse_turn (X.quad B q V) (quadTurn X B q V) (blockEquiv B) (coarseEquiv X B)
  · intro j y f
    dsimp only [quadTurn, StepOn.quad, StepOn.energyIn, blockEquiv, coarseEquiv,
      finsetEquiv, Sum.map, Prod.map, id]
    exact ker_isoM_coarse_turn X hO hβ hex y j f
  · exact quadZeta_turn X hO hβ B q V

private theorem quadObs_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (B : Finset G') (q : Config G n) (V : Config G' n) (y : B) :
    (quadTurn X B q V).obs (blockEquiv B y) = (X.quad B q V).obs y := by
  dsimp only [quadTurn, StepOn.quad, StepOn.energyIn, blockEquiv, finsetEquiv]
  change (V (- - (y : G')) : Amb n) -
    (reflected X).chosen (fun _ => none) (fun x => q ((siteTurn X).symm x)) (- (y : G')) =
      (V y : Amb n) - X.chosen (fun _ => none) q y
  rw [neg_neg, chosen_turn X hg]

/-- A comparison of the fine physical rows on the quadratic branch. -/
private theorem phys_fine_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') {β β' : EdgeCoef}
    (hO : X.O.root = edgeKer β) (hO' : X.O.root' = edgeKer β')
    (hβ : β.IsTurnInvariant) (hβ' : β'.IsTurnInvariant) (hM : X.O.IsCovariant X.g)
    (B : Finset G') (V : Config G' n) (q : Config G n) (i : Fin 2) (e : EdgeOf G) :
    (reflected X).phys (B.map (Equiv.neg G').toEmbedding)
      (fun x => q ((siteTurn X).symm x)) (fun Y => V (-Y)) (.inl (i,edgeTurn X e)) =
      - X.phys B q V (.inl (i,e)) := by
  classical
  simp only [StepOn.phys]
  by_cases he : e ∈ X.edges B
  · have he' := (edges_turn X hg.lawful B e).2 he
    rw [dite_eq_left he', dite_eq_left he]
    change (quadTurn X B q V).X (i,fineEquiv X hg.lawful B ⟨e,he⟩) -
      (quadTurn X B q V).zw (.inl (i,fineEquiv X hg.lawful B ⟨e,he⟩)) = _
    rw [quadX_turn X hg.lawful hO hβ, quadZw_fine_turn X hg.lawful hc hM hO' hβ',
      neg_sub_neg, neg_sub]
  · have he' : edgeTurn X e ∉ (reflected X).edges (B.map (Equiv.neg G').toEmbedding) :=
      fun h => he ((edges_turn X hg.lawful B e).1 h)
    rw [dite_eq_right he', dite_eq_right he, neg_zero]

private theorem phys_coarse_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    {β' : EdgeCoef} (hO' : X.O.root' = edgeKer β') (hβ' : β'.IsTurnInvariant)
    (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (B : Finset G') (V : Config G' n) (q : Config G n) (y : G') :
    (reflected X).phys (B.map (Equiv.neg G').toEmbedding)
      (fun x => q ((siteTurn X).symm x)) (fun Y => V (-Y)) (.inr (-y)) =
      X.phys B q V (.inr y) := by
  classical
  simp only [StepOn.phys]
  by_cases hy : y ∈ B
  · have hy' : -y ∈ B.map (Equiv.neg G').toEmbedding := by simp [hy]
    rw [dite_eq_left hy', dite_eq_left hy]
    change (quadTurn X B q V).obs (blockEquiv B ⟨y,hy⟩) -
      (quadTurn X B q V).zw (.inr (blockEquiv B ⟨y,hy⟩)) = _
    rw [quadObs_turn X hg, quadZw_coarse_turn X hO' hβ' hex]
  · have hy' : -y ∉ B.map (Equiv.neg G').toEmbedding := by simp [hy]
    rw [dite_eq_right hy', dite_eq_right hy]

private theorem phys_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') {β β' : EdgeCoef}
    (hO : X.O.root = edgeKer β) (hO' : X.O.root' = edgeKer β')
    (hβ : β.IsTurnInvariant) (hβ' : β'.IsTurnInvariant)
    (hM : X.O.IsCovariant X.g) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (B : Finset G') (V : Config G' n) (q : Config G n) (r : RowOf G ⊕ G') :
    (reflected X).phys (B.map (Equiv.neg G').toEmbedding)
      (fun x => q ((siteTurn X).symm x)) (fun Y => V (-Y)) (rowTurn X r) =
      match r with
      | .inl _ => - X.phys B q V r
      | .inr _ => X.phys B q V r := by
  rcases r with ⟨i,e⟩ | y
  · exact phys_fine_turn X hg hc hO hO' hβ hβ' hM B V q i e
  · exact phys_coarse_turn X hg hO' hβ' hex B V q y

private theorem reflect_turnSq (hg : X.g.IsLawful) (s : StepState n G G') (x : G) :
    (reflected X).turnSq (turnState X s).V (turnState X s).q (siteTurn X x) =
      X.turnSq s.V s.q x := by
  unfold StepOn.turnSq
  rw [reflect_parent X hg]
  change ‖(s.q ((siteTurn X).symm (siteTurn X x)) : Amb n) - X.parent s.V x‖ ^ 2 = _
  rw [Equiv.symm_apply_apply]

private theorem reflect_coord (hg : X.g.IsLawful) (s : StepState n G G') (x : G) :
    (reflected X).coord (turnState X s).V (turnState X s).q (siteTurn X x) =
      X.coord s.V s.q x := by
  unfold StepOn.coord
  rw [reflect_parent X hg]
  change tang (X.parent s.V x : Amb n) (s.q ((siteTurn X).symm (siteTurn X x))) = _
  rw [Equiv.symm_apply_apply]

def rowSign {G G' : Type} (r : RowOf G ⊕ G') : ℝ :=
  Sum.elim (fun _ => -1) (fun _ => 1) r

theorem rowSign_sq {G G' : Type} (r : RowOf G ⊕ G') : rowSign r * rowSign r = 1 := by
  cases r <;> norm_num [rowSign]

theorem rowK_sign {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    {β : EdgeCoef} (hO : X.O.root = edgeKer β) (hβ : β.IsTurnInvariant)
    (ha : X.O.avg = X.g.avg) (r : RowOf G ⊕ G') (x : G) :
    (reflected X).rowK (rowTurn X r) (siteTurn X x) = rowSign r * X.rowK r x := by
  rcases r with ⟨i,e⟩ | y
  · change (reflected X).rowK (.inl (i,edgeTurn X e)) (siteTurn X x) =
      -1 * X.rowK (.inl (i,e)) x
    rw [rowK_turn_fine X hO hβ, neg_one_mul]
  · change -(reflected X).ker.avg (-y) (siteTurn X x) = 1 * -X.ker.avg y x
    rw [ker_avg_turn X hg ha, one_mul]

theorem affine_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') {β β' : EdgeCoef}
    (hO : X.O.root = edgeKer β) (hO' : X.O.root' = edgeKer β')
    (hβ : β.IsTurnInvariant) (hβ' : β'.IsTurnInvariant) (ha : X.O.avg = X.g.avg)
    (hM : X.O.IsCovariant X.g) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (s : StepState n G G') (r : RowOf G ⊕ G') :
    (reflected X).affine (turnState X s) (rowTurn X r) = rowSign r • X.affine s r := by
  classical
  unfold StepOn.affine
  rw [parentFun_turn X hg.lawful]
  have hp := phys_turn X hg hc hO hO' hβ hβ' hM hex s.B s.V (X.parent s.V) r
  have hp' : (reflected X).phys (turnState X s).B
      (fun x => X.parent s.V ((siteTurn X).symm x)) (turnState X s).V (rowTurn X r) =
      rowSign r • X.phys s.B (X.parent s.V) s.V r := by
    rcases r with ⟨i,e⟩ | y <;> simpa [turnState,rowSign] using hp
  rw [hp', smul_add]
  congr 1
  have hf : (reflected X).fixed (turnState X s).B (turnState X s).m =
      (X.fixed s.B s.m).map (siteTurn X).toEmbedding := by
    ext x
    obtain ⟨y,rfl⟩ := (siteTurn X).surjective x
    simpa using fixed_turn X hg.lawful hc s y
  rw [hf, Finset.sum_map, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change ((reflected X).rowK (rowTurn X r) (siteTurn X x) *
      (reflected X).cutA ((reflected X).turnSq (turnState X s).V (turnState X s).q
        (siteTurn X x))) • (reflected X).coord (turnState X s).V (turnState X s).q
        (siteTurn X x) = _
  rw [rowK_sign X hg hO hβ ha, reflect_turnSq X hg.lawful, reflect_coord X hg.lawful]
  have hcut : (reflected X).cutA = X.cutA := rfl
  rw [hcut, smul_smul, mul_assoc]

end SigmaModel.Margins
