module

public import SigmaModel.Proofs.Step.Symmetry.Edges
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Defs.Obs.Mirror

/-!
# Square actions of the plane (FormalSymmetry, L1093, L1972)
Quarter turns act on every grid; exchanging axes requires a reflective grid.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.StepSymmetry

def quarterEquiv : Lattice ≃ Lattice where
  toFun := quarterTurn
  invFun x := -quarterTurn x
  left_inv x := by funext i; fin_cases i <;> simp [quarterTurn]
  right_inv x := by funext i; fin_cases i <;> simp [quarterTurn]

def swapEquiv : Lattice ≃ Lattice where
  toFun := swapAxes
  invFun := swapAxes
  left_inv := swapAxes_swapAxes
  right_inv := swapAxes_swapAxes

theorem quarter_add (x y : Lattice) : quarterTurn (x + y) = quarterTurn x + quarterTurn y := by
  funext i
  fin_cases i <;> simp [quarterTurn, add_comm]

theorem quarter_sub (x y : Lattice) : quarterTurn (x - y) = quarterTurn x - quarterTurn y := by
  funext i
  fin_cases i <;> simp [quarterTurn, sub_eq_add_neg, add_comm]

theorem quarter_mat (g : StepGrid) (Y : Lattice) :
    quarterTurn (g.mat *ᵥ Y) = g.mat *ᵥ quarterTurn Y := by
  funext i
  fin_cases i <;> simp [quarterTurn, StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    add_comm]

theorem swap_add (x y : Lattice) : swapAxes (x + y) = swapAxes x + swapAxes y := by
  funext i
  fin_cases i <;> rfl

def turnEdgeEquiv (c : Lattice) : EdgeOf Lattice ≃ EdgeOf Lattice where
  toFun e := ((turnEdge e).1 + c, (turnEdge e).2)
  invFun e := (quarterEquiv.symm (e.1 - c + if e.2 = 0 then unitStep 0 else 0), 1 - e.2)
  left_inv e := by
    rcases e with ⟨x,i⟩
    fin_cases i <;> apply Prod.ext
    · change quarterEquiv.symm (quarterTurn x + c - c + 0) = x
      rw [add_sub_cancel_right, add_zero]
      exact quarterEquiv.symm_apply_apply x
    · change (1 - 1 : Fin 2) = 0
      decide
    · change quarterEquiv.symm (quarterTurn x - unitStep 0 + c - c + unitStep 0) = x
      rw [add_sub_cancel_right, sub_add_cancel]
      exact quarterEquiv.symm_apply_apply x
    · change (1 - 0 : Fin 2) = 1
      decide
  right_inv e := by
    rcases e with ⟨x,i⟩
    fin_cases i <;> apply Prod.ext
    · change quarterTurn (quarterEquiv.symm (x - c + unitStep 0)) - unitStep 0 + c = x
      rw [show quarterTurn (quarterEquiv.symm (x - c + unitStep 0)) =
        x - c + unitStep 0 from quarterEquiv.apply_symm_apply _]
      abel
    · rfl
    · change quarterTurn (quarterEquiv.symm (x - c + 0)) + c = x
      rw [show quarterTurn (quarterEquiv.symm (x - c + 0)) =
        x - c + 0 from quarterEquiv.apply_symm_apply _]
      abel
    · rfl

def swapEdgeEquiv : EdgeOf Lattice ≃ EdgeOf Lattice where
  toFun := swapEdge
  invFun := swapEdge
  left_inv e := by
    rcases e with ⟨x,i⟩
    exact Prod.ext (swapAxes_swapAxes x) (by change 1 - (1 - i) = i; fin_cases i <;> decide)
  right_inv e := by
    rcases e with ⟨x,i⟩
    exact Prod.ext (swapAxes_swapAxes x) (by change 1 - (1 - i) = i; fin_cases i <;> decide)

def turnEdges (c : Lattice) : EdgeMove Periods.plane
    (quarterEquiv.trans (Equiv.addRight c)) where
  edge := turnEdgeEquiv c
  reversed := fun e => e.2 = 1
  base r := by
    rcases r with ⟨x,i⟩
    fin_cases i
    · rfl
    · change quarterTurn x - unitStep 0 + c = quarterTurn (x + unitStep 1) + c
      funext j
      fin_cases j <;> simp [quarterTurn, unitStep, Matrix.vecHead, Matrix.vecTail]
      ring
  tip r := by
    rcases r with ⟨x,i⟩
    fin_cases i
    · change quarterTurn x + c + unitStep 1 = quarterTurn (x + unitStep 0) + c
      funext j
      fin_cases j <;> simp [quarterTurn, unitStep, Matrix.vecHead, Matrix.vecTail]
      ring
    · change quarterTurn x - unitStep 0 + c + unitStep 0 = quarterTurn x + c
      abel

def swapEdges : EdgeMove Periods.plane swapEquiv where
  edge := swapEdgeEquiv
  reversed := fun _ => false
  base _ := rfl
  tip r := by
    rcases r with ⟨x,i⟩
    change swapAxes x + unitStep (1 - i) = swapAxes (x + unitStep i)
    rw [swap_add]
    congr 1
    funext j
    fin_cases i <;> fin_cases j <;> rfl

theorem turn_sign (c : Lattice) (e : EdgeOf Lattice) :
    (turnEdges c).sign e = turnSign e.2 := by
  rcases e with ⟨x,i⟩
  fin_cases i <;> rfl

theorem turn_root (c : Lattice) {ε : EdgeCoef} (h : ε.IsTurnInvariant) :
    KernelMoved (turnEdges c).edge (turnEdges c).edge (turnEdges c).sign (turnEdges c).sign
      (edgeKer ε) := by
  intro e f
  change ε ((turnEdge f).1 + c - ((turnEdge e).1 + c)) (turnEdge e).2 (turnEdge f).2 =
    (turnEdges c).sign e * (turnEdges c).sign f * edgeKer ε e f
  rw [add_sub_add_right_eq_sub, turn_sign, turn_sign]
  exact h e f

theorem swap_root {ε : EdgeCoef} (h : ε.swap = ε) :
    KernelMoved swapEdges.edge swapEdges.edge swapEdges.sign swapEdges.sign (edgeKer ε) := by
  intro e f
  change ε (swapAxes f.1 - swapAxes e.1) (1 - e.2) (1 - f.2) = 1 * 1 * edgeKer ε e f
  rw [← swapAxes_sub, one_mul, one_mul]
  exact congrFun (congrFun (congrFun h (f.1 - e.1)) e.2) f.2

theorem avg_turn {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) (Y x : Lattice) :
    g.avg (quarterTurn Y) (g.turn x) = g.avg Y x := by
  have h : g.turn x - g.mat *ᵥ quarterTurn Y = g.turn (x - g.mat *ᵥ Y) := by
    simp only [StepGrid.turn, quarter_sub, quarter_mat]
    abel
  unfold StepGrid.avg
  rw [h, StepGrid.weight, hg.lawful.rawWeight_turn hg.bump]
  rfl

theorem avg_swap {g : StepGrid} (hg : g.IsReflective) (Y x : Lattice) :
    g.avg (swapAxes Y) (swapAxes x) = g.avg Y x := by
  have he := g.swapGrid_mulVec Y
  rw [g.swapGrid_of_isReflective hg] at he
  unfold StepGrid.avg
  rw [he, ← swapAxes_sub]
  have hw := g.weight_swap (x - g.mat *ᵥ Y)
  rwa [g.swapGrid_of_isReflective hg] at hw

private theorem cov_of_precision_move {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (e : Lattice ≃ Lattice)
    (hp : ∀ x y, g.precision κ (e x) (e y) = g.precision κ x y) :
    ∀ x y, C (e x) (e y) = C x y := by
  classical
  let D (x y : Lattice) := C (e x) (e y)
  have hD : ObsFold.AbsBound D := by
    obtain ⟨r, c, hr, hc, hb⟩ := ObsFold.cov_abs hC
    refine ⟨r, c, hr, hc, ?_, ?_⟩
    · intro x
      simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hb ⊢
      exact ⟨e.summable_iff.mpr (hb.1 (e x)).1,
        (e.tsum_eq (fun y => ‖C (e x) y‖)).le.trans (hb.1 (e x)).2⟩
    · intro y
      simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hb ⊢
      exact ⟨e.summable_iff.mpr (hb.2 (e y)).1,
        (e.tsum_eq (fun x => ‖C x (e y)‖)).le.trans (hb.2 (e y)).2⟩
  have hl : kerMul D (g.precision κ) = kerOne := by
    funext x y
    unfold kerMul D
    have he := e.tsum_eq (fun z => C (e x) z * g.precision κ z (e y))
    simp only [hp] at he
    rw [he]
    change kerMul C (g.precision κ) (e x) (e y) = _
    rw [hC.left]
    simp [kerOne, e.injective.eq_iff]
  have h : D = C := calc
    D = kerMul D kerOne := (ObsFold.kerMul_one_right D).symm
    _ = kerMul D (kerMul (g.precision κ) C) := by rw [hC.right]
    _ = kerMul (kerMul D (g.precision κ)) C :=
      (ObsFold.kerMul_assoc hD (ObsFold.precision_abs hg hκ) (ObsFold.cov_abs hC)).symm
    _ = C := by rw [hl, ObsFold.kerMul_one_left]
  exact fun x y => congrFun (congrFun h x) y

theorem cov_turn {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C) (x y : Lattice) :
    C (g.turn x) (g.turn y) = C x y := by
  apply cov_of_precision_move hg hκ hC (quarterEquiv.trans (Equiv.addRight g.offset)) _ x y
  intro x y
  change g.precision κ (g.turn x) (g.turn y) = _
  have hd : g.turn y - g.turn x = quarterTurn (y - x) := by
    simp [StepGrid.turn, quarter_sub]
  simp only [StepGrid.precision, convKer, hd, hκ.turn, hg.lawful.index_turn, avg_turn hg]
  have he := quarterEquiv.injective.eq_iff (a := g.index x) (b := g.index y)
  change (quarterTurn (g.index x) = quarterTurn (g.index y) ↔ _) at he
  simp only [he]

theorem cov_swap {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (hr : g.IsReflective) (hs : ∀ x, κ (swapAxes x) = κ x) (x y : Lattice) :
    C (swapAxes x) (swapAxes y) = C x y := by
  apply cov_of_precision_move hg hκ hC swapEquiv _ x y
  intro x y
  change g.precision κ (swapAxes x) (swapAxes y) = _
  have hi (x : Lattice) := g.index_swap x
  have hi' (x : Lattice) : g.index (swapAxes x) = swapAxes (g.index x) := by
    simpa only [g.swapGrid_of_isReflective hr] using hi x
  simp only [StepGrid.precision, convKer, ← swapAxes_sub, hs, hi', avg_swap hr,
    swapAxes_injective.eq_iff]

theorem quarter_disp (r : Site 0 0) :
    toLattice (sqMap (true, true, false) r) = quarterTurn (toLattice r) := by
  funext i
  fin_cases i <;> rfl

theorem swap_disp (r : Site 0 0) :
    toLattice (sqMap (true, false, false) r) = swapAxes (toLattice r) := by
  funext i
  fin_cases i <;> rfl

theorem turn_unitSum (H : Site 0 0 → Formal Lattice Lattice) :
    (∑ μ : Fin 2, (H (sqMap (true, true, false) (step 0 0 μ)) +
      H (sqMap (true, true, false) (-step 0 0 μ)))) =
      ∑ μ : Fin 2, (H (step 0 0 μ) + H (-step 0 0 μ)) := by
  simp [Fin.sum_univ_two, step, sqMap]
  ring

theorem swap_unitSum (H : Site 0 0 → Formal Lattice Lattice) :
    (∑ μ : Fin 2, (H (sqMap (true, false, false) (step 0 0 μ)) +
      H (sqMap (true, false, false) (-step 0 0 μ)))) =
      ∑ μ : Fin 2, (H (step 0 0 μ) + H (-step 0 0 μ)) := by
  simp [Fin.sum_univ_two, step, sqMap]
  ring

def composeCode (g k : Bool × Bool × Bool) : Bool × Bool × Bool :=
  let signs := if g.1 then (k.2.2, k.2.1) else k.2
  (g.1 ^^ k.1, g.2.1 ^^ signs.1, g.2.2 ^^ signs.2)

theorem sqMap_comp (g k : Bool × Bool × Bool) (x : Site 0 0) :
    sqMap g (sqMap k x) = sqMap (composeCode g k) x := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> rcases k with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [sqMap, composeCode]

theorem composeCode_injective (g : Bool × Bool × Bool) : Function.Injective (composeCode g) := by
  have h : ∀ (g k j : Bool × Bool × Bool), composeCode g k = composeCode g j → k = j := by
    decide
  exact fun k j => h g k j

theorem image_composeCode {sym : Finset (Bool × Bool × Bool)}
    (hs : sym = Finset.univ ∨ sym = turnCodes) {g : Bool × Bool × Bool} (hg : g ∈ sym) :
    sym.image (composeCode g) = sym := by
  apply Finset.eq_of_subset_of_card_le
  · rcases hs with rfl | rfl
    · exact Finset.subset_univ _
    · have hclosed : ∀ g k : Bool × Bool × Bool, g ∈ turnCodes → k ∈ turnCodes →
          composeCode g k ∈ turnCodes := by
        rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _⟩ <;> simp [turnCodes, composeCode]
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact hclosed g j hg hj
  · rw [Finset.card_image_of_injective _ (composeCode_injective g)]

theorem symSum_move {sym : Finset (Bool × Bool × Bool)}
    (hs : sym = Finset.univ ∨ sym = turnCodes) {g : Bool × Bool × Bool} (hg : g ∈ sym)
    {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    (H : (Fin h → Site 0 0 × Site 0 0) → Formal Lattice Lattice) :
    ∑ γ ∈ sym, H (fun j => (sqMap g (sqMap γ (r j).1), sqMap g (sqMap γ (r j).2))) =
      ∑ γ ∈ sym, H (mapPairs γ r) := by
  simp only [sqMap_comp]
  calc
    _ = ∑ γ ∈ sym, H (mapPairs (composeCode g γ) r) := rfl
    _ = ∑ γ ∈ sym.image (composeCode g), H (mapPairs γ r) := by
      rw [Finset.sum_image (fun _ _ _ _ hh => composeCode_injective g hh)]
    _ = _ := by rw [image_composeCode hs hg]

theorem turn_faceWeight (Y o : Lattice) :
    cornerWeight Periods.plane (quarterTurn Y - unitStep 0) (quarterTurn o) =
      cornerWeight Periods.plane Y o := by
  classical
  have h0 : quarterTurn Y - unitStep 0 = quarterTurn (Y + unitStep 1) := by
    funext i
    fin_cases i <;> (simp [quarterTurn, unitStep]; try ring)
  have h1 : quarterTurn Y - unitStep 0 + unitStep 0 = quarterTurn Y := sub_add_cancel _ _
  have h2 : quarterTurn Y - unitStep 0 + unitStep 1 =
      quarterTurn (Y + unitStep 0 + unitStep 1) := by
    funext i
    fin_cases i <;> (simp [quarterTurn, unitStep, Matrix.vecHead, Matrix.vecTail]; try ring)
  have h3 : quarterTurn Y - unitStep 0 + unitStep 0 + unitStep 1 =
      quarterTurn (Y + unitStep 0) := by
    rw [sub_add_cancel, quarter_add]
    congr 1
    funext i
    fin_cases i <;> rfl
  have he (x y : Lattice) : quarterTurn x = quarterTurn y ↔ x = y :=
    quarterEquiv.injective.eq_iff
  have e0 : (quarterTurn Y - unitStep 0 = quarterTurn o) ↔ Y + unitStep 1 = o := by
    rw [h0, he]
  have e1 : (quarterTurn Y - unitStep 0 + unitStep 0 = quarterTurn o) ↔ Y = o := by
    rw [h1, he]
  have e2 : (quarterTurn Y - unitStep 0 + unitStep 1 = quarterTurn o) ↔
      Y + unitStep 0 + unitStep 1 = o := by rw [h2, he]
  have e3 : (quarterTurn Y - unitStep 0 + unitStep 0 + unitStep 1 = quarterTurn o) ↔
      Y + unitStep 0 = o := by rw [h3, he]
  let F (x y : Lattice) : ℝ := @ite ℝ (x = y) (Classical.propDecidable _) 1 0
  unfold cornerWeight
  change (F (quarterTurn Y - unitStep 0) (quarterTurn o) +
      F (quarterTurn Y - unitStep 0 + Periods.plane.step 0) (quarterTurn o) +
      F (quarterTurn Y - unitStep 0 + Periods.plane.step 1) (quarterTurn o) +
      F (quarterTurn Y - unitStep 0 + Periods.plane.step 0 + Periods.plane.step 1)
        (quarterTurn o)) / 4 =
    (F Y o + F (Y + Periods.plane.step 0) o + F (Y + Periods.plane.step 1) o +
      F (Y + Periods.plane.step 0 + Periods.plane.step 1) o) / 4
  have hu (i : Fin 2) : Periods.plane.step i = unitStep i := rfl
  rw [hu 0, hu 1]
  have E0 : F (quarterTurn Y - unitStep 0) (quarterTurn o) = F (Y + unitStep 1) o := by
    simp only [F, e0]; congr
  have E1 : F (quarterTurn Y - unitStep 0 + unitStep 0) (quarterTurn o) = F Y o := by
    simp only [F, e1]; congr
  have E2 : F (quarterTurn Y - unitStep 0 + unitStep 1) (quarterTurn o) =
      F (Y + unitStep 0 + unitStep 1) o := by simp only [F, e2]; congr
  have E3 : F (quarterTurn Y - unitStep 0 + unitStep 0 + unitStep 1) (quarterTurn o) =
      F (Y + unitStep 0) o := by simp only [F, e3]; congr
  rw [E3, E2, E1, E0]
  ring

theorem swap_faceWeight (Y o : Lattice) :
    cornerWeight Periods.plane (swapAxes Y) (swapAxes o) = cornerWeight Periods.plane Y o := by
  classical
  have h0 : swapAxes Y + unitStep 0 = swapAxes (Y + unitStep 1) := by
    rw [swap_add]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h1 : swapAxes Y + unitStep 1 = swapAxes (Y + unitStep 0) := by
    rw [swap_add]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h2 : swapAxes Y + unitStep 0 + unitStep 1 = swapAxes (Y + unitStep 0 + unitStep 1) := by
    have h01 : swapAxes (unitStep 0) = unitStep 1 := by
      funext i
      fin_cases i <;> rfl
    have h10 : swapAxes (unitStep 1) = unitStep 0 := by
      funext i
      fin_cases i <;> rfl
    rw [swap_add, swap_add, h01, h10]
    abel
  have e0 : (swapAxes Y + unitStep 0 = swapAxes o) ↔ Y + unitStep 1 = o := by
    rw [h0, swapAxes_injective.eq_iff]
  have e1 : (swapAxes Y + unitStep 1 = swapAxes o) ↔ Y + unitStep 0 = o := by
    rw [h1, swapAxes_injective.eq_iff]
  have e2 : (swapAxes Y + unitStep 0 + unitStep 1 = swapAxes o) ↔
      Y + unitStep 0 + unitStep 1 = o := by rw [h2, swapAxes_injective.eq_iff]
  let F (x y : Lattice) : ℝ := @ite ℝ (x = y) (Classical.propDecidable _) 1 0
  unfold cornerWeight
  change (F (swapAxes Y) (swapAxes o) + F (swapAxes Y + Periods.plane.step 0) (swapAxes o) +
      F (swapAxes Y + Periods.plane.step 1) (swapAxes o) +
      F (swapAxes Y + Periods.plane.step 0 + Periods.plane.step 1) (swapAxes o)) / 4 =
    (F Y o + F (Y + Periods.plane.step 0) o + F (Y + Periods.plane.step 1) o +
      F (Y + Periods.plane.step 0 + Periods.plane.step 1) o) / 4
  have hu (i : Fin 2) : Periods.plane.step i = unitStep i := rfl
  rw [hu 0, hu 1]
  have E0 : F (swapAxes Y) (swapAxes o) = F Y o := by
    simp only [F, swapAxes_injective.eq_iff]
    congr
  have E1 : F (swapAxes Y + unitStep 0) (swapAxes o) = F (Y + unitStep 1) o := by
    simp only [F, e0]; congr
  have E2 : F (swapAxes Y + unitStep 1) (swapAxes o) = F (Y + unitStep 0) o := by
    simp only [F, e1]; congr
  have E3 : F (swapAxes Y + unitStep 0 + unitStep 1) (swapAxes o) =
      F (Y + unitStep 0 + unitStep 1) o := by simp only [F, e2]; congr
  rw [E3, E2, E1, E0]
  ring

/-- On the plane the formal input can use the kernels themselves. -/
def planeInput (n : ℕ) (c₀ : ℝ) (sym : Finset (Bool × Bool × Bool))
    (g : StepGrid) (O : StepOps Lattice Lattice) (a : PolyCoef) : FormalInput Lattice Lattice :=
  ⟨n, g, Periods.plane, Periods.plane, O, c₀, sym, a⟩

theorem formalInput_plane (n : ℕ) (c₀ : ℝ) (sym : Finset (Bool × Bool × Bool))
    (g : StepGrid) (O : StepOps Lattice Lattice) (a : PolyCoef) :
    formalInput n c₀ sym g O a Periods.plane Periods.plane = planeInput n c₀ sym g O a := by
  simp only [formalInput, StepOps.fold_plane, planeInput]

noncomputable def turnAction {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') (n : ℕ) (a : PolyCoef) :
    SpatialAction (planeInput n 𝒞.c₀ sym g O a) := by
  let I := planeInput n 𝒞.c₀ sym g O a
  let E := turnEdges g.offset
  let E' := turnEdges 0
  let f := quarterEquiv.trans (Equiv.addRight g.offset)
  let f' := quarterEquiv.trans (Equiv.addRight 0)
  have hp (x : Lattice) : I.parent (f x) = f' (I.parent x) := by
    change g.index (g.turn x) = quarterTurn (g.index x) + 0
    rw [add_zero, h.regular.grid.lawful.index_turn]
  have hR : KernelMoved E.edge E.edge E.sign E.sign O.root := by
    rw [h.regular.step.2.2.2.1]
    exact turn_root g.offset h.regular.root.turn
  have hR' : KernelMoved E'.edge E'.edge E'.sign E'.sign O.root' := by
    rw [h.regular.step.2.2.2.2]
    exact turn_root 0 h.regular.root'.turn
  have hrow : KernelMoved E.row f E.rowSign (fun _ => 1) I.rows := E.row_move hR
  have hrow' : KernelMoved E'.row f' E'.rowSign (fun _ => 1) I.rows' := E'.row_move hR'
  have hs : sym = Finset.univ ∨ sym = turnCodes :=
    h.symm.elim Or.inr (fun hh => Or.inl hh.1)
  have hγ : (true, true, false) ∈ sym := by
    rcases hs with rfl | rfl
    · exact Finset.mem_univ _
    · simp [turnCodes]
  refine {
    fine := f
    coarse := f'
    rows := E.row
    rows' := E'.row
    faces := quarterEquiv.trans (Equiv.addRight (-unitStep 0))
    sign := E.rowSign
    sign' := E'.rowSign
    signFace := fun _ => 1
    sign_sq := E.rowSign_sq
    sign'_sq := E'.rowSign_sq
    signFace_sq := fun _ => one_mul _
    parent := hp
    cov := ?_
    avg := ?_
    row := hrow
    row' := hrow'
    isoM := ?_
    isoN := ?_
    fineWeight := ?_
    coarseWeight := ?_
    faceWeight := ?_
    disp := sqMap (true, true, false)
    disp_move := ?_
    unitSum := turn_unitSum
    symSum := symSum_move hs hγ }
  · intro x y
    change O.cov (g.turn x) (g.turn y) = 1 * 1 * O.cov x y
    rw [h.regular.step.1, one_mul, one_mul]
    exact cov_turn h.regular.grid h.regular.form h.regular.cov x y
  · intro Y x
    change O.avg (quarterTurn Y + 0) (g.turn x) = 1 * 1 * O.avg Y x
    rw [add_zero, one_mul, one_mul, h.regular.step.2.2.1]
    exact avg_turn h.regular.grid Y x
  · intro r t
    cases r with
    | inl r =>
      change O.isoM (.inl (r.1, ((turnEdge r.2).1 + g.offset, (turnEdge r.2).2)))
        (t.1, ((turnEdge t.2).1 + 0, (turnEdge t.2).2)) =
        (turnEdges g.offset).sign r.2 * (turnEdges 0).sign t.2 * O.isoM (.inl r) t
      rw [add_zero, turn_sign, turn_sign]
      exact h.regular.covariant.isoM_turn r.1 r.2 t
    | inr Y =>
      change O.isoM (.inr (f' Y)) (E'.row t) = 1 * E'.rowSign t * O.isoM (.inr Y) t
      rw [h.regular.exact.isoM_coarse, h.regular.exact.isoM_coarse, one_mul]
      exact (hrow' t Y).trans (by rw [mul_one]; rfl)
  · intro r t
    cases r with
    | inl r =>
      change O.isoN (.inl (r.1, ((turnEdge r.2).1 + 0, (turnEdge r.2).2)))
        (t.1, ((turnEdge t.2).1 + 0, (turnEdge t.2).2)) =
        (turnEdges 0).sign r.2 * (turnEdges 0).sign t.2 * O.isoN (.inl r) t
      rw [add_zero, add_zero, turn_sign, turn_sign]
      exact h.regular.covariant.isoN_turn r t
    | inr Y =>
      change O.isoN (.inr (quarterTurn Y + -unitStep 0))
        (t.1, ((turnEdge t.2).1 + 0, (turnEdge t.2).2)) =
        1 * (turnEdges 0).sign t.2 * O.isoN (.inr Y) t
      rw [add_zero, one_mul, turn_sign, ← sub_eq_add_neg]
      exact h.regular.covariant.isoN_turn' Y t
  · intro Y r
    exact E.endWeight_move (T' := Periods.plane) (g := g) (f' := f') hp Y r.2
  · intro Y r
    exact E'.coarseWeight_move Y r.2
  · intro Y Z
    change cornerWeight Periods.plane (quarterTurn Z + -unitStep 0) (quarterTurn Y + 0) =
      cornerWeight Periods.plane Z Y
    rw [add_zero, ← sub_eq_add_neg, turn_faceWeight]
  · intro o r
    change g.turn (o + toLattice r) = g.turn o + toLattice (sqMap (true, true, false) r)
    rw [quarter_disp, StepGrid.turn, StepGrid.turn, quarter_add]
    abel

noncomputable def swapAction {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (h : O.IsAdapted 𝒞 g Finset.univ κ C ε ε') (n : ℕ) (a : PolyCoef) :
    SpatialAction (planeInput n 𝒞.c₀ Finset.univ g O a) := by
  let I := planeInput n 𝒞.c₀ Finset.univ g O a
  have hs := h.symm.resolve_left (by decide : (Finset.univ : Finset (Bool × Bool × Bool)) ≠
    turnCodes)
  obtain ⟨hr, hκ, hε, hε', hO⟩ := hs.2
  have hp (x : Lattice) : I.parent (swapEquiv x) = swapEquiv (I.parent x) := by
    change g.index (swapAxes x) = swapAxes (g.index x)
    have he := g.index_swap x
    simpa only [g.swapGrid_of_isReflective hr] using he
  have hR : KernelMoved swapEdges.edge swapEdges.edge swapEdges.sign swapEdges.sign O.root := by
    rw [h.regular.step.2.2.2.1]
    exact swap_root hε
  have hR' : KernelMoved swapEdges.edge swapEdges.edge swapEdges.sign swapEdges.sign O.root' := by
    rw [h.regular.step.2.2.2.2]
    exact swap_root hε'
  have hrow : KernelMoved swapEdges.row swapEquiv swapEdges.rowSign (fun _ => 1) I.rows :=
    swapEdges.row_move hR
  have hrow' : KernelMoved swapEdges.row swapEquiv swapEdges.rowSign (fun _ => 1) I.rows' :=
    swapEdges.row_move hR'
  refine {
    fine := swapEquiv
    coarse := swapEquiv
    rows := swapEdges.row
    rows' := swapEdges.row
    faces := swapEquiv
    sign := swapEdges.rowSign
    sign' := swapEdges.rowSign
    signFace := fun _ => -1
    sign_sq := swapEdges.rowSign_sq
    sign'_sq := swapEdges.rowSign_sq
    signFace_sq := fun _ => by norm_num
    parent := hp
    cov := ?_
    avg := ?_
    row := hrow
    row' := hrow'
    isoM := ?_
    isoN := ?_
    fineWeight := ?_
    coarseWeight := ?_
    faceWeight := fun Y Z => swap_faceWeight Z Y
    disp := sqMap (true, false, false)
    disp_move := ?_
    unitSum := swap_unitSum
    symSum := symSum_move (Or.inl rfl) (Finset.mem_univ _) }
  · intro x y
    change O.cov (swapAxes x) (swapAxes y) = 1 * 1 * O.cov x y
    rw [one_mul, one_mul, h.regular.step.1]
    exact cov_swap h.regular.grid h.regular.form h.regular.cov hr hκ x y
  · intro Y x
    change O.avg (swapAxes Y) (swapAxes x) = 1 * 1 * O.avg Y x
    rw [one_mul, one_mul, h.regular.step.2.2.1]
    exact avg_swap hr Y x
  · intro r t
    cases r with
    | inl r =>
      change O.isoM (.inl (r.1, swapEdge r.2)) (t.1, swapEdge t.2) =
        1 * 1 * O.isoM (.inl r) t
      rw [one_mul, one_mul]
      exact hO.isoM r.1 r.2 t
    | inr Y =>
      change O.isoM (.inr (swapEquiv Y)) (swapEdges.row t) =
        1 * swapEdges.rowSign t * O.isoM (.inr Y) t
      rw [h.regular.exact.isoM_coarse, h.regular.exact.isoM_coarse, one_mul]
      exact (hrow' t Y).trans (by rw [mul_one]; rfl)
  · intro r t
    cases r with
    | inl r =>
      change O.isoN (.inl (r.1, swapEdge r.2)) (t.1, swapEdge t.2) =
        1 * 1 * O.isoN (.inl r) t
      rw [one_mul, one_mul]
      exact hO.isoN r t
    | inr Y =>
      change O.isoN (.inr (swapAxes Y)) (t.1, swapEdge t.2) =
        -1 * 1 * O.isoN (.inr Y) t
      rw [mul_one, neg_one_mul]
      exact hO.isoN' Y t
  · intro Y r
    exact swapEdges.endWeight_move (T' := Periods.plane) (g := g) (f' := swapEquiv) hp Y r.2
  · intro Y r
    exact swapEdges.coarseWeight_move Y r.2
  · intro o r
    change swapAxes (o + toLattice r) = swapAxes o + toLattice (sqMap (true, false, false) r)
    rw [swap_add, swap_disp]

end SigmaModel.StepSymmetry









