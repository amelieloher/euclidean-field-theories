module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.EdgeLift.Forms
import SigmaModel.Proofs.Obs.EdgeLift.Symmetry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Half-turn symmetry for the incoming bonds in Margins (L1347–L1350, L1405)
-/

@[expose] public section

namespace SigmaModel.Margins

open scoped Matrix

def halfSite {G : Type*} [AddCommGroup G] (c : G) : G ≃ G where
  toFun x := c - x
  invFun x := c - x
  left_inv x := sub_sub_cancel c x
  right_inv x := sub_sub_cancel c x

def halfEdge {G : Type} [AddCommGroup G] (c : G) (s : Fin 2 → G) : EdgeOf G ≃ EdgeOf G where
  toFun e := (c - e.1 - s e.2, e.2)
  invFun e := (c - e.1 - s e.2, e.2)
  left_inv e := Prod.ext (by simp [sub_sub]) rfl
  right_inv e := Prod.ext (by simp [sub_sub]) rfl

def quarterEdge (c : Lattice) (e : EdgeOf Lattice) : EdgeOf Lattice :=
  ((turnEdge e).1 + c, (turnEdge e).2)

theorem quarterEdge_twice (c : Lattice) (e : EdgeOf Lattice) :
    quarterEdge c (quarterEdge c e) =
      halfEdge (fun i => quarterTurn c i + c i) unitStep e := by
  rcases e with ⟨x, i⟩
  fin_cases i <;> apply Prod.ext
  all_goals first | rfl | (funext j; fin_cases j <;>
    simp [quarterEdge, turnEdge, halfEdge, quarterTurn, unitStep, Matrix.vecHead,
      Matrix.vecTail] <;> ring)

private theorem turn_sign_product (e f : EdgeOf Lattice) (c d : Lattice) :
    (turnSign (quarterEdge c e).2 * turnSign (quarterEdge d f).2) *
      (turnSign e.2 * turnSign f.2) = 1 := by
  rcases e with ⟨x, i⟩
  rcases f with ⟨y, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [quarterEdge, turnEdge, turnSign]

theorem halfEdge_zero (e : EdgeOf Lattice) :
    quarterEdge 0 (quarterEdge 0 e) = halfEdge 0 unitStep e := by
  rw [quarterEdge_twice]
  congr
  funext i
  fin_cases i <;> simp [quarterTurn]

theorem half_index {g : StepGrid} (hg : g.IsLawful) (x : Lattice) :
    g.index (halfSite g.twiceCentre x) = -g.index x := by
  have hs : halfSite g.twiceCentre x = g.turn (g.turn x) := by
    funext i
    fin_cases i <;> simp [halfSite, StepGrid.twiceCentre, StepGrid.turn, quarterTurn,
      Matrix.vecHead, Matrix.vecTail] <;> ring
  rw [hs, hg.index_turn, hg.index_turn, ObsEdgeLift.turn_twice]

theorem grad_half {G : Type} [AddCommGroup G] (c : G) (s : Fin 2 → G)
    (e : EdgeOf G) (x : G) :
    gradKer s (halfEdge c s e) (halfSite c x) = -gradKer s e x := by
  classical
  have hbase : halfSite c x = (halfEdge c s e).1 ↔ x = e.1 + s e.2 := by
    change c - x = c - e.1 - s e.2 ↔ _
    rw [sub_sub, sub_right_inj]
  have htip : halfSite c x = (halfEdge c s e).1 + s (halfEdge c s e).2 ↔ x = e.1 := by
    change c - x = c - e.1 - s e.2 + s e.2 ↔ _
    rw [sub_add_cancel, sub_right_inj]
  simp only [gradKer, hbase, htip, neg_sub]

theorem row_half {G : Type} [AddCommGroup G] (c : G) (s : Fin 2 → G) (κ : ℝ)
    {E : EdgeOf G → EdgeOf G → ℝ}
    (hE : ∀ e f, E (halfEdge c s e) (halfEdge c s f) = E e f)
    (r : RowOf G) (x : G) :
    rowKer s κ E (r.1, halfEdge c s r.2) (halfSite c x) = -rowKer s κ E r x := by
  unfold rowKer
  split_ifs
  · rw [grad_half, mul_neg]
  · unfold kerMul
    rw [← (halfEdge c s).tsum_eq, ← tsum_neg]
    exact tsum_congr fun _ => by rw [hE, grad_half, mul_neg]

theorem root_half {β : EdgeCoef} (hβ : β.IsTurnInvariant) (c : Lattice) (e f : EdgeOf Lattice) :
    edgeKer β (halfEdge c unitStep e) (halfEdge c unitStep f) = edgeKer β e f := by
  have he (z : EdgeOf Lattice) : halfEdge c unitStep z =
      ((halfEdge 0 unitStep z).1 + c, z.2) := by
    apply Prod.ext
    · change c - z.1 - unitStep z.2 = 0 - z.1 - unitStep z.2 + c
      abel
    · rfl
  rw [he e, he f]
  have ht : edgeKer β (((halfEdge 0 unitStep e).1 + c), e.2)
      (((halfEdge 0 unitStep f).1 + c), f.2) =
      edgeKer β (halfEdge 0 unitStep e) (halfEdge 0 unitStep f) := by
    simp only [edgeKer, halfEdge, Equiv.coe_fn_mk, add_sub_add_right_eq_sub]
  rw [ht, ← halfEdge_zero, ← halfEdge_zero]
  have h₁ : ∀ z, quarterEdge 0 z = turnEdge z := by simp [quarterEdge]
  calc
    _ = (turnSign (quarterEdge 0 e).2 * turnSign (quarterEdge 0 f).2) *
      edgeKer β (quarterEdge 0 e) (quarterEdge 0 f) := by
        simpa only [h₁] using hβ (quarterEdge 0 e) (quarterEdge 0 f)
    _ = _ := by
      rw [show edgeKer β (quarterEdge 0 e) (quarterEdge 0 f) =
        (turnSign e.2 * turnSign f.2) * edgeKer β e f by simpa only [h₁] using hβ e f,
        ← mul_assoc, turn_sign_product, one_mul]

theorem edgePlace_half (c : Lattice) (e : EdgeOf Lattice) :
    edgePlace (halfEdge c unitStep e) = 2 • c - edgePlace e := by
  funext i
  change 2 * (c i - e.1 i - unitStep e.2 i) + unitStep e.2 i =
    (2 • c : Lattice) i - (2 * e.1 i + unitStep e.2 i)
  simp only [Pi.smul_apply, two_nsmul]
  ring

theorem blockPlace_half (g : StepGrid) (Y : Lattice) :
    g.blockPlace (-Y) = 2 • g.twiceCentre - g.blockPlace Y := by
  funext i
  simp only [StepGrid.blockPlace, Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply, two_nsmul,
    Pi.add_apply]
  ring

theorem coarsePlace_half (g : StepGrid) (e : EdgeOf Lattice) :
    g.coarsePlace (halfEdge 0 unitStep e) = 2 • g.twiceCentre - g.coarsePlace e := by
  funext i
  simp only [StepGrid.coarsePlace, edgePlace_half, smul_zero, zero_sub, Matrix.mulVec_neg,
    Pi.neg_apply, Pi.sub_apply, two_nsmul, Pi.add_apply]
  ring

private theorem placeDist_half (c x y : Lattice) :
    placeDist (2 • c - x) (2 • c - y) = placeDist x y := by
  unfold placeDist
  rw [show (2 • c - x) - (2 • c - y) = -(x - y) by abel, ObsTorus.euclNorm_neg]

theorem cut_root_half {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    {β : EdgeCoef} (hO : O.root = edgeKer β) (hβ : β.IsTurnInvariant)
    (c : Lattice) (e f : EdgeOf Lattice) :
    (O.cut g s).root (halfEdge c unitStep e) (halfEdge c unitStep f) =
      (O.cut g s).root e f := by
  simp only [StepOps.cut, edgePlace_half, placeDist_half, hO, root_half hβ]

theorem isoM_half {O : StepOps Lattice Lattice} {g : StepGrid}
    (h : O.IsCovariant g) (i j : Fin 2) (e f : EdgeOf Lattice) :
    O.isoM (Sum.inl (i, halfEdge g.twiceCentre unitStep e)) (j, halfEdge 0 unitStep f) =
      O.isoM (Sum.inl (i, e)) (j, f) := by
  have he : quarterEdge g.offset (quarterEdge g.offset e) = halfEdge g.twiceCentre unitStep e := by
    rw [quarterEdge_twice]
    congr
    funext i
    fin_cases i <;> simp [StepGrid.twiceCentre, quarterTurn]; ring
  have hturn (e f : EdgeOf Lattice) :
      O.isoM (Sum.inl (i, quarterEdge g.offset e)) (j, quarterEdge 0 f) =
        (turnSign e.2 * turnSign f.2) * O.isoM (Sum.inl (i, e)) (j, f) := by
    simpa only [quarterEdge, add_zero, Prod.eta] using h.isoM_turn i e (j, f)
  rw [← he, ← halfEdge_zero, hturn, hturn, ← mul_assoc, turn_sign_product, one_mul]

theorem cut_isoM_fine_half {O : StepOps Lattice Lattice} {g : StepGrid} {s : ℝ}
    (h : O.IsCovariant g) (i j : Fin 2) (e f : EdgeOf Lattice) :
    (O.cut g s).isoM (Sum.inl (i, halfEdge g.twiceCentre unitStep e))
      (j, halfEdge 0 unitStep f) = (O.cut g s).isoM (Sum.inl (i, e)) (j, f) := by
  simp only [StepOps.cut, Sum.elim_inl, edgePlace_half, coarsePlace_half, placeDist_half,
    isoM_half h]
  by_cases hb : placeDist (edgePlace e) (g.coarsePlace f) ≤ s <;> simp [hb]

theorem cut_isoM_coarse_half {O : StepOps Lattice Lattice} {g : StepGrid} {s κ : ℝ}
    {β : EdgeCoef} (h : O.IsExact unitStep unitStep κ)
    (hO : O.root' = edgeKer β) (hβ : β.IsTurnInvariant)
    (Y : Lattice) (i : Fin 2) (f : EdgeOf Lattice) :
    (O.cut g s).isoM (Sum.inr (-Y)) (i, halfEdge 0 unitStep f) =
      -(O.cut g s).isoM (Sum.inr Y) (i, f) := by
  have he := row_half 0 unitStep κ (root_half hβ 0) (i, f) Y
  simp only [halfSite, Equiv.coe_fn_mk, zero_sub] at he
  simp only [StepOps.cut, Sum.elim_inr, blockPlace_half, coarsePlace_half, placeDist_half,
    h.isoM_coarse, hO, he]
  split <;> simp_all

end SigmaModel.Margins
