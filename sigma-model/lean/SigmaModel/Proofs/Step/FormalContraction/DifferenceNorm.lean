module

public import SigmaModel.Proofs.Step.FormalContraction.DifferenceRows

/-!
# Lipschitz bound of the diagonal substitution at the same rate
L6845–L6850. One changed prediction factor is counted in each tensor product,
including the compensating unit terms of a quadratic.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

theorem dot_sub_left (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {f f' g : Lattice → ℝ} (hf : RowSummable (fun y => ω (.out y)) f)
    (hf' : RowSummable (fun y => ω (.out y)) f')
    (hg : RowSummable (fun y => ω (.out y)) g) :
    dotSeries (f-f') g = dotSeries f g - dotSeries f' g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ f',
    dot_add_left ω hω hf (rowSummable_smul hf' (-1)) hg, dot_smul_left, neg_one_smul,
    sub_eq_add_neg]

theorem dot_sub_right (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {f g g' : Lattice → ℝ} (hf : RowSummable (fun y => ω (.out y)) f)
    (hg : RowSummable (fun y => ω (.out y)) g)
    (hg' : RowSummable (fun y => ω (.out y)) g') :
    dotSeries f (g-g') = dotSeries f g - dotSeries f g' := by
  rw [dot_comm f, dot_sub_left ω hω hg hg' hf, dot_comm g f, dot_comm g' f]

theorem norm_dot_diff (ω : Leg Lattice Lattice → ℝ) (hω : ∀ a, 0 < ω a)
    {f f' g g' : Lattice → ℝ}
    (hf : RowSummable (fun y => ω (.out y)) f)
    (hf' : RowSummable (fun y => ω (.out y)) f')
    (hg : RowSummable (fun y => ω (.out y)) g)
    (hg' : RowSummable (fun y => ω (.out y)) g') :
    (dotSeries f g-dotSeries f' g').NormLe ω
      (rowNorm (fun y => ω (.out y)) (f-f') * rowNorm (fun y => ω (.out y)) g +
        rowNorm (fun y => ω (.out y)) f' * rowNorm (fun y => ω (.out y)) (g-g')) := by
  have he : dotSeries f g-dotSeries f' g' = dotSeries (f-f') g + dotSeries f' (g-g') := by
    rw [dot_sub_left ω hω hf hf' hg, dot_sub_right ω hω hf' hg hg']
    abel
  rw [he]
  have hw : ∀ y, 0 ≤ ω (.out y) := fun _ => (hω _).le
  exact norm_add (norm_dot ω hω (rowSummable_sub hw hf hf') hg)
    (norm_dot ω hω hf' (rowSummable_sub hw hg hg'))

/-- Telescoping one of finitely many factors in a product. -/
theorem norm_prod_diff {ι : Type*} {ω : Leg Lattice Lattice → ℝ} (hω : ∀ a, 0 ≤ ω a)
    (S : Finset ι) (F G : ι → Gram Lattice Lattice) (w : ι → ℝ) {B t : ℝ}
    (_hB : 0 ≤ B) (_ht : 0 ≤ t) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hF : ∀ i ∈ S, (F i).NormLe ω (B*w i))
    (hG : ∀ i ∈ S, (G i).NormLe ω (B*w i))
    (hD : ∀ i ∈ S, (F i-G i).NormLe ω (B*t*w i)) :
    ((∏ i ∈ S,F i)-(∏ i ∈ S,G i)).NormLe ω
      ((S.card : ℝ)*B^S.card*t*∏ i ∈ S,w i) := by
  induction S using Finset.induction_on with
  | empty => simpa using norm_zero hω
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi]
    have hFprod := norm_prod hω S (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    have hp := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj => hG j (Finset.mem_insert_of_mem hj))
      (fun j hj => hD j (Finset.mem_insert_of_mem hj))
    rw [show F i * (∏ j ∈ S,F j) - G i * (∏ j ∈ S,G j) =
      (F i-G i)*(∏ j ∈ S,F j)+G i*((∏ j ∈ S,F j)-(∏ j ∈ S,G j)) by ring]
    refine norm_mono (norm_add (norm_mul (hD i (Finset.mem_insert_self _ _)) hFprod)
      (norm_mul (hG i (Finset.mem_insert_self _ _)) hp)) (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

noncomputable def differenceFactor (K σ₀ c : ℝ) : ℝ :=
  max 1 (max ((3*K)^2) (6*K*rowDifferenceConstant σ₀ c))

theorem norm_predDot_difference {I J : FormalInput Lattice Lattice}
    (hf : I.fine = Periods.plane) (hf' : J.fine = Periods.plane)
    (hg : I.grid.IsLawful) (hGrid : J.grid = I.grid)
    {σ σ₀ K c t : ℝ} (hσ : 0 ≤ σ) (hσσ₀ : σ ≤ σ₀) (hσc : σ ≤ c/2)
    (hK : 0 ≤ K) (hc : 0 < c) (ht : 0 ≤ t)
    (hI : PredictionRows I.grid I.ops.pred σ K)
    (hJ : PredictionRows I.grid J.ops.pred σ K)
    (hDiff : KernelLe (fun x Y => Periods.plane.dist x
      (Periods.plane.blockBase I.grid Periods.plane Y)) c
      (fun x Y => I.ops.pred x Y-J.ops.pred x Y) t t)
    (o : Lattice) (ho : I.grid.index o = 0) (r s : Site 0 0) :
    (predictionDot I o r s-predictionDot J o r s).NormLe (polyLegWeight σ)
      (differenceFactor K σ₀ c*t*(polyWeight σ r*polyWeight σ s)) := by
  rw [predictionDot_eq I hf o ho, predictionDot_eq J hf' o (by rw [hGrid];exact ho),
    hGrid]
  let g := I.grid
  let R := rowDifferenceConstant σ₀ c
  let w := latticeWeight σ
  let D := predArray g I.ops.pred o
  let D' := predArray g J.ops.pred o
  have h1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hw (r : Lattice) : 0 ≤ w r := (latticeWeight_pos σ r).le
  have hR : 0 ≤ R := (rowDifferenceConstant_pos hc).le
  have hRr := predArray_difference g hg I.ops.pred J.ops.pred hc ht hσ hσσ₀ hσc hDiff
    o (toLattice r) ho
  have hRs := predArray_difference g hg I.ops.pred J.ops.pred hc ht hσ hσσ₀ hσc hDiff
    o (toLattice s) ho
  have bd (P : Lattice → Lattice → ℝ) (hP : PredictionRows g P σ K) (r : Lattice) :
      rowNorm w (predArray g P o r) ≤ 3*K*w r := by
    exact (hP.array_bound hg.side_pos hK o r).trans
      (mul_le_mul_of_nonneg_right (div_le_self (by positivity) h1) (hw r))
  have hn := norm_dot_diff (polyLegWeight σ) (polyLegWeight_pos σ)
    (hI.array_sum o (toLattice r)) (hJ.array_sum o (toLattice r))
    (hI.array_sum o (toLattice s)) (hJ.array_sum o (toLattice s))
  refine norm_mono hn ?_
  have hprod1 := mul_le_mul hRr.2 (bd I.ops.pred hI (toLattice s))
    (rowNorm_nonneg hw) (mul_nonneg (mul_nonneg hR ht) (hw _))
  have hprod2 := mul_le_mul (bd J.ops.pred hJ (toLattice r)) hRs.2
    (rowNorm_nonneg hw) (mul_nonneg (by positivity) (hw _))
  refine (add_le_add hprod1 hprod2).trans ?_
  change R*t*latticeWeight σ (toLattice r) * (3*K*latticeWeight σ (toLattice s)) +
    3*K*latticeWeight σ (toLattice r)*(R*t*latticeWeight σ (toLattice s)) ≤ _
  rw [latticeWeight_site,latticeWeight_site]
  calc
    _ = (6*K*R)*t*(polyWeight σ r*polyWeight σ s) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) ht) (by unfold polyWeight; positivity)

private theorem sq_unit_weight (σ : ℝ) (i : Fin 2) :
    polyWeight σ (step 0 0 i) = polyWeight σ (1,0) ∧
      polyWeight σ (-step 0 0 i) = polyWeight σ (1,0) := by
  rw [← latticeWeight_site σ (step 0 0 i), ← latticeWeight_site σ (-step 0 0 i),
    toLattice_step_eq,toLattice_neg_step_eq,latticeWeight_formula,latticeWeight_formula,
    norm_units, ObsEnergy.euclNorm_neg,norm_units]
  have he : sqNorm ((1,0) : Site 0 0) = 1 := by
    change ((1 : ℤ) : ℝ)^2 + ((0 : ℤ) : ℝ)^2 = 1
    norm_num
  simp [polyWeight,he]

/-- A bound on a difference of the individual predicted scalar-product factors. -/
structure DotDifferenceData (I J : FormalInput Lattice Lattice) (σ B t : ℝ) : Prop where
  sym_eq : I.sym = J.sym
  sym : I.sym = turnCodes ∨ I.sym = Finset.univ
  B_pos : 0 < B
  t_nonneg : 0 ≤ t
  left : ∀ o ∈ I.grid.block, ∀ r s : Site 0 0,
    (predictionDot I o r s).NormLe (polyLegWeight σ) (B*(polyWeight σ r*polyWeight σ s))
  right : ∀ o ∈ I.grid.block, ∀ r s : Site 0 0,
    (predictionDot J o r s).NormLe (polyLegWeight σ) (B*(polyWeight σ r*polyWeight σ s))
  diff : ∀ o ∈ I.grid.block, ∀ r s : Site 0 0,
    (predictionDot I o r s-predictionDot J o r s).NormLe (polyLegWeight σ)
      (B*t*(polyWeight σ r*polyWeight σ s))

theorem mk_dotDifferenceData {I J : FormalInput Lattice Lattice}
    (hf : I.fine = Periods.plane) (hf' : J.fine = Periods.plane)
    (hg : I.grid.IsLawful) (hGrid : J.grid = I.grid) (hSymEq : I.sym = J.sym)
    (hs : I.sym = turnCodes ∨ I.sym = Finset.univ)
    {σ σ₀ K c t : ℝ} (hσ : 0 ≤ σ) (hσσ₀ : σ ≤ σ₀) (hσc : σ ≤ c/2)
    (hK : 0 ≤ K) (hc : 0 < c) (ht : 0 ≤ t)
    (hI : PredictionRows I.grid I.ops.pred σ K)
    (hJ : PredictionRows I.grid J.ops.pred σ K)
    (hDiff : KernelLe (fun x Y => Periods.plane.dist x
      (Periods.plane.blockBase I.grid Periods.plane Y)) c
      (fun x Y => I.ops.pred x Y-J.ops.pred x Y) t t) :
    DotDifferenceData I J σ (differenceFactor K σ₀ c) t := by
  let B := differenceFactor K σ₀ c
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ I.grid.side := by exact_mod_cast hg.side_pos
  have hconst : (3*K/I.grid.side)^2 ≤ B :=
    (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) h1) _).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨hSymEq,hs,hB,ht,?_,?_,?_⟩
  · intro o ho r s
    apply norm_mono (norm_predictionDot I hf hI hg.side_pos hK o
      ((ObsGrid.mem_block_iff_index hg o).mp ho) r s)
    exact mul_le_mul_of_nonneg_right hconst (by unfold polyWeight; positivity)
  · intro o ho r s
    have ho' := (ObsGrid.mem_block_iff_index hg o).mp ho
    have hjg : J.grid.IsLawful := hGrid.symm ▸ hg
    have hJ' : PredictionRows J.grid J.ops.pred σ K := hGrid.symm ▸ hJ
    apply norm_mono (norm_predictionDot J hf' hJ' hjg.side_pos hK o
      (hGrid.symm ▸ ho') r s)
    rw [hGrid]
    exact mul_le_mul_of_nonneg_right hconst (by unfold polyWeight; positivity)
  · intro o ho r s
    exact norm_predDot_difference hf hf' hg hGrid hσ hσσ₀ hσc hK hc ht hI hJ hDiff
      o ((ObsGrid.mem_block_iff_index hg o).mp ho) r s

private theorem norm_square_difference {I J : FormalInput Lattice Lattice} {σ B t : ℝ}
    (h : DotDifferenceData I J σ B t) (o : Lattice) (ho : o ∈ I.grid.block) :
    (predictionSquare I o-predictionSquare J o).NormLe (polyLegWeight σ)
      (B*t*polyWeight σ (1,0)^2) := by
  unfold predictionSquare
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hn := norm_sum (fun a => (polyLegWeight_pos σ a).le) (Finset.univ : Finset (Fin 2))
    (F := fun i => (predictionDot I o (step 0 0 i) (step 0 0 i) +
      predictionDot I o (-step 0 0 i) (-step 0 0 i)) -
      (predictionDot J o (step 0 0 i) (step 0 0 i) +
      predictionDot J o (-step 0 0 i) (-step 0 0 i)))
    (fun i _ => by
      have h1 := h.diff o ho (step 0 0 i) (step 0 0 i)
      have h2 := h.diff o ho (-step 0 0 i) (-step 0 0 i)
      rw [(sq_unit_weight σ i).1] at h1
      rw [(sq_unit_weight σ i).2] at h2
      rw [show (predictionDot I o (step 0 0 i) (step 0 0 i) +
        predictionDot I o (-step 0 0 i) (-step 0 0 i)) -
        (predictionDot J o (step 0 0 i) (step 0 0 i) +
        predictionDot J o (-step 0 0 i) (-step 0 0 i)) =
        (predictionDot I o (step 0 0 i) (step 0 0 i) -
          predictionDot J o (step 0 0 i) (step 0 0 i)) +
        (predictionDot I o (-step 0 0 i) (-step 0 0 i) -
          predictionDot J o (-step 0 0 i) (-step 0 0 i)) by abel]
      exact norm_add h1 h2)
  refine norm_mono (norm_smul hn _) (le_of_eq ?_)
  norm_num [Finset.sum_const, nsmul_eq_mul]
  ring

theorem norm_predictionPoly_difference {I J : FormalInput Lattice Lattice} {σ B t : ℝ}
    (h : DotDifferenceData I J σ B t) (o : Lattice) (ho : o ∈ I.grid.block) {j : ℕ}
    (r : Fin j → Site 0 0 × Site 0 0) :
    (predictionPoly I o r-predictionPoly J o r).NormLe (polyLegWeight σ)
      ((j : ℝ)*B^j*t*pairWeight σ r) := by
  let F := fun γ => ∏ i, predictionDot I o (sqMap γ (r i).1) (sqMap γ (r i).2)
  let G := fun γ => ∏ i, predictionDot J o (sqMap γ (r i).1) (sqMap γ (r i).2)
  have hs : 0 < I.sym.card := by exact_mod_cast sym_card_pos h.sym
  have hw (γ : Bool × Bool × Bool) (i : Fin j) :
      polyWeight σ (sqMap γ (r i).1)*polyWeight σ (sqMap γ (r i).2) =
        polyWeight σ (r i).1*polyWeight σ (r i).2 := by
    simp only [← latticeWeight_site σ (sqMap γ _),← symMap_toLattice,latticeWeight_sym,
      latticeWeight_site]
  have hn (γ : Bool × Bool × Bool) :
      (F γ-G γ).NormLe (polyLegWeight σ)
        ((j : ℝ)*B^j*t*∏ i, polyWeight σ (r i).1*polyWeight σ (r i).2) := by
    have hh := norm_prod_diff (fun a => (polyLegWeight_pos σ a).le) Finset.univ
      (fun i => predictionDot I o (sqMap γ (r i).1) (sqMap γ (r i).2))
      (fun i => predictionDot J o (sqMap γ (r i).1) (sqMap γ (r i).2))
      (fun i => polyWeight σ (sqMap γ (r i).1)*polyWeight σ (sqMap γ (r i).2))
      h.B_pos.le h.t_nonneg (fun _ _ => by unfold polyWeight; positivity)
      (fun i _ => h.left o ho _ _) (fun i _ => h.right o ho _ _)
      (fun i _ => h.diff o ho _ _)
    simpa only [F,G,Finset.card_univ,Fintype.card_fin,hw] using hh
  have havg := norm_average (fun a => (polyLegWeight_pos σ a).le) I.sym hs
    (fun γ => F γ-G γ) (fun γ _ => hn γ)
  unfold predictionPoly
  rw [← h.sym_eq]
  by_cases hj : j=1
  · subst j
    simp only [ite_true]
    let d := ∑ i, dispInner (r i).1 (r i).2
    let u := (I.sym.card : ℝ)⁻¹
    change (u • (∑ γ ∈ I.sym, F γ) - d • predictionSquare I o -
      (u • (∑ γ ∈ I.sym, G γ) - d • predictionSquare J o)).NormLe _ _
    have he : u • (∑ γ ∈ I.sym, F γ) - d • predictionSquare I o -
        (u • (∑ γ ∈ I.sym, G γ) - d • predictionSquare J o) =
        u • (∑ γ ∈ I.sym, (F γ - G γ)) -
          d • (predictionSquare I o - predictionSquare J o) := by
      rw [Finset.sum_sub_distrib,smul_sub,smul_sub]
      abel
    rw [he]
    have hS := norm_smul (norm_square_difference h o ho) (∑ i, dispInner (r i).1 (r i).2)
    refine norm_mono (norm_sub havg hS) (le_of_eq ?_)
    simp only [pairWeight,Fin.prod_univ_one,Fin.sum_univ_one,ite_true,Nat.cast_one,pow_one,
      one_mul]
    ring
  · simp only [ite_eq_right hj,sub_zero,pairWeight,add_zero]
    change (((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, F γ) -
      ((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, G γ)).NormLe _ _
    rw [← smul_sub,← Finset.sum_sub_distrib]
    exact havg

theorem norm_predictionSlot_difference {I J : FormalInput Lattice Lattice}
    (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hf' : J.fine = Periods.plane) (hc' : J.coarse = Periods.plane)
    (hg : I.grid.IsLawful) (hGrid : J.grid = I.grid)
    {σ B t K U : ℝ} (h : DotDifferenceData I J σ B t)
    (hI : PredictionRows I.grid I.ops.pred σ K)
    (hJ : PredictionRows J.grid J.ops.pred σ K) (hK : 0 ≤ K)
    (p : ℕ × ℕ) (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) (ha : FamilyLe σ U a) :
    (predictionSlot I 0 p a-predictionSlot J 0 p a).NormLe (polyLegWeight σ)
      (I.grid.block.card*((p.2 : ℝ)*B^p.2*t*U)) := by
  let W := fun r => |a r| * pairWeight σ r
  let G := (p.2 : ℝ)*B^p.2*t
  have hG : 0 ≤ G := by
    have hB := h.B_pos
    have ht := h.t_nonneg
    dsimp [G]
    positivity
  have hW : Summable W := summable_of_sum_le
    (fun r => mul_nonneg (abs_nonneg _) (weight_nonneg σ r)) ha
  have hg' : J.grid.IsLawful := hGrid.symm ▸ hg
  have hs' : J.sym = turnCodes ∨ J.sym = Finset.univ := h.sym_eq ▸ h.sym
  have normI (o : Lattice) (ho : o ∈ I.grid.block) (r : Fin p.2 → Site 0 0 × Site 0 0) :
      (a r • predictionPoly I o r).NormLe (polyLegWeight σ) (diagonalGain I.grid K p.2*W r) := by
    apply norm_mono (norm_smul (norm_predictionPoly I hf h.sym hI hg.side_pos hK o
      ((ObsGrid.mem_block_iff_index hg o).mp ho) r) (a r))
    dsimp [W]
    ring_nf
    rfl
  have normJ (o : Lattice) (ho : o ∈ I.grid.block) (r : Fin p.2 → Site 0 0 × Site 0 0) :
      (a r • predictionPoly J o r).NormLe (polyLegWeight σ) (diagonalGain J.grid K p.2*W r) := by
    have ho' : o ∈ J.grid.block := hGrid.symm ▸ ho
    apply norm_mono (norm_smul (norm_predictionPoly J hf' hs' hJ hg'.side_pos hK o
      ((ObsGrid.mem_block_iff_index hg' o).mp ho') r) (a r))
    dsimp [W]
    ring_nf
    rfl
  have normD (o : Lattice) (ho : o ∈ I.grid.block) :
      (gramSum (fun r => a r • predictionPoly I o r) -
        gramSum (fun r => a r • predictionPoly J o r)).NormLe (polyLegWeight σ) (G*U) := by
    rw [gramSum_sub _ _
      (norm_family_abs (polyLegWeight_pos σ) (normI o ho) (hW.mul_left _))
      (norm_family_abs (polyLegWeight_pos σ) (normJ o ho) (hW.mul_left _))]
    refine norm_gramSum (polyLegWeight_pos σ) (M := fun r => G*W r) ?_ (hW.mul_left G) ?_
    · intro r
      rw [← smul_sub]
      exact norm_mono (norm_smul (norm_predictionPoly_difference h o ho r) (a r))
        (le_of_eq (by dsimp [G,W]; ring))
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hW.tsum_le_of_sum_le ha) hG
  unfold predictionSlot
  rw [gramSum_finset _ I.grid.block (fun o ho => by
    rw [siteWeight_block I hf hc hg, ite_eq_right ho, zero_smul]),
    gramSum_finset _ J.grid.block (fun o ho => by
      rw [siteWeight_block J hf' hc' hg', ite_eq_right ho, zero_smul]), hGrid,
    ← Finset.sum_sub_distrib]
  refine norm_mono (norm_sum (fun a => (polyLegWeight_pos σ a).le) I.grid.block
    (B := fun _ => G*U) fun o ho => ?_) (le_of_eq (by simp [G]))
  rw [siteWeight_block I hf hc hg,siteWeight_block J hf' hc' hg',hGrid,
    ite_eq_left ho,one_smul,one_smul]
  exact normD o ho

theorem predictionSlot_family_difference {I J : FormalInput Lattice Lattice}
    (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hf' : J.fine = Periods.plane) (hc' : J.coarse = Periods.plane)
    (hg : I.grid.IsLawful) (hGrid : J.grid = I.grid)
    {σ B t K U : ℝ} (hσ : 0 ≤ σ) (h : DotDifferenceData I J σ B t)
    (hI : PredictionRows I.grid I.ops.pred σ K)
    (hJ : PredictionRows J.grid J.ops.pred σ K) (hK : 0 ≤ K)
    (p : ℕ × ℕ) (a : (Fin p.2 → Site 0 0 × Site 0 0) → ℝ) (ha : FamilyLe σ U a) :
    FamilyLe σ ((1+2*polyWeight σ (1,0)^2) *
      (I.grid.block.card*((p.2 : ℝ)*B^p.2*t*U)))
      (coefFamily p.2 (predictionSlot I 0 p a)-coefFamily p.2 (predictionSlot J 0 p a)) := by
  rw [← coefFamily_sub]
  apply family_of_norm (by positivity)
    (norm_predictionSlot_difference hf hc hf' hc' hg hGrid h hI hJ hK p a ha)
  intro r
  rw [monomialWeight_pairs]
  simp only [polyLegWeight,latticeWeight_site]
  exact pairWeight_le_product hσ r

end SigmaModel.FormalContraction
