module

public import SigmaModel.Proofs.Obs.EdgeMap.SignedKernels
public import SigmaModel.Proofs.Obs.EdgeMap.MirrorData
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-! Quarter-turn reindexing of fine and coarse lattice kernels, L984. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

open ObsEdgeLift

def quarterEquiv : Lattice ≃ Lattice where
  toFun := quarterTurn
  invFun x := ![x 1,-x 0]
  left_inv x := by ext i; fin_cases i <;> simp [quarterTurn]
  right_inv x := by ext i; fin_cases i <;> simp [quarterTurn]

def turnEdgeEquiv : EdgeOf Lattice ≃ EdgeOf Lattice where
  toFun := turnEdge
  invFun e := (quarterEquiv.symm (e.1-shift (1-e.2)),1-e.2)
  left_inv e := by
    rw [turnEdge_eq]
    simp [show ∀ x, quarterTurn x = quarterEquiv x from fun _ => rfl]
  right_inv e := by
    rw [turnEdge_eq]
    simp [show ∀ x, quarterTurn x = quarterEquiv x from fun _ => rfl]

def siteTurn (t : Lattice) : SignedEquiv Lattice Lattice :=
  ⟨quarterEquiv.trans (Equiv.addRight t),fun _ => 1,by simp⟩

def edgeTurn (t : Lattice) : SignedEquiv (EdgeOf Lattice) (EdgeOf Lattice) :=
  ⟨turnEdgeEquiv.trans (edgeShift t),fun e => turnSign e.2,
    fun e => by rcases e with ⟨x,i⟩; fin_cases i <;> norm_num [turnSign]⟩

theorem edgeTurn_apply (t : Lattice) (e : EdgeOf Lattice) :
    (edgeTurn t).equiv e = ((turnEdge e).1+t,(turnEdge e).2) := rfl

theorem quarter_mat (g : StepGrid) (Y : Lattice) :
    quarterTurn (g.mat *ᵥ Y) = g.mat *ᵥ quarterTurn Y := by
  funext i
  fin_cases i <;> simp [quarterTurn,StepGrid.mat,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    add_comm]

theorem grad_turn (t : Lattice) :
    signedPull (edgeTurn t) (siteTurn t) (gradKer unitStep) = gradKer unitStep := by
  funext e y
  rcases e with ⟨x,i⟩
  have hinj (a b : Lattice) : quarterTurn a = quarterTurn b ↔ a=b :=
    quarterEquiv.injective.eq_iff
  have h0 : quarterTurn (unitStep 0) = unitStep 1 := by decide
  have h1 : quarterTurn (unitStep 1) = -unitStep 0 := by decide
  have h (a b : Lattice) : quarterTurn a+t = quarterTurn b+t ↔ a=b := by
    rw [add_left_inj,hinj]
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl|rfl
  · change (1:ℝ)*1*gradKer unitStep (quarterTurn x+t,1) (quarterTurn y+t) =
      gradKer unitStep (x,0) y
    simp only [one_mul,gradKer]
    rw [add_right_comm (quarterTurn x) t (unitStep 1),← h0,← quarter_add,h,h]
  · change (-1:ℝ)*1*gradKer unitStep (quarterTurn x-unitStep 0+t,0) (quarterTurn y+t) =
      gradKer unitStep (x,1) y
    simp only [mul_one,gradKer]
    have he : quarterTurn x - unitStep 0 + t + unitStep 0 = quarterTurn x+t := by abel
    rw [he,show quarterTurn x-unitStep 0+t = quarterTurn (x+unitStep 1)+t by
      rw [quarter_add,h1,sub_eq_add_neg],h,h]
    ring

theorem edgeKer_turn {β : EdgeCoef} (h : β.IsTurnInvariant) (t : Lattice) :
    signedPull (edgeTurn t) (edgeTurn t) (edgeKer β) = edgeKer β := by
  funext e f
  have he := h e f
  change turnSign e.2*turnSign f.2 *
    edgeKer β ((turnEdge e).1+t,(turnEdge e).2) ((turnEdge f).1+t,(turnEdge f).2) =
      edgeKer β e f
  rw [show edgeKer β ((turnEdge e).1+t,(turnEdge e).2)
      ((turnEdge f).1+t,(turnEdge f).2) = edgeKer β (turnEdge e) (turnEdge f) from
        edgeKer_translate β t (turnEdge e) (turnEdge f), he]
  have h1 := (edgeTurn t).sign_sq e
  have h2 := (edgeTurn t).sign_sq f
  change turnSign e.2*turnSign e.2 = 1 at h1
  change turnSign f.2*turnSign f.2 = 1 at h2
  calc
    _ = (turnSign e.2*turnSign e.2)*(turnSign f.2*turnSign f.2)*
        edgeKer β e f := by ring
    _ = _ := by rw [h1,h2,one_mul,one_mul]

theorem avg_turn {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    signedPull (siteTurn 0) (siteTurn g.offset) g.avg = g.avg := by
  funext Y z
  have he : g.turn z - g.mat *ᵥ quarterTurn Y = g.turn (z-g.mat *ᵥ Y) := by
    simp only [StepGrid.turn,quarter_sub,quarter_mat]
    abel
  change (1:ℝ)*1*g.avg (quarterTurn Y+0) (g.turn z) = g.avg Y z
  simp only [one_mul,add_zero]
  rw [StepGrid.avg,he,StepGrid.weight,hg.lawful.rawWeight_turn hg.bump]
  rfl

theorem Input.pred_turn {A : ℕ → ℝ} {F : FormClass} {c B : ℝ} (H : Input A F c B) :
    signedPull (siteTurn H.g.offset) (siteTurn 0) (H.g.pred H.C) = H.g.pred H.C := by
  obtain ⟨a,b,ha,hb,hcov⟩ := Covariance.proof A F H.g.side
  obtain ⟨_,C,_,hu,_,hs⟩ := hcov H.g H.grid rfl H.κ H.form
  have h := hu H.C H.cov
  have hC : signedPull (siteTurn H.g.offset) (siteTurn H.g.offset) H.C = H.C := by
    funext x y
    change (1:ℝ)*1*H.C (H.g.turn x) (H.g.turn y) = H.C x y
    simp only [one_mul]
    rw [h]
    exact hs.2.2.1 x y
  rw [ObsFold.pred_eq H.grid.lawful,← signedPull_mul,hC,← signedPull_transpose,avg_turn H.grid]

end SigmaModel.ObsEdgeMap
