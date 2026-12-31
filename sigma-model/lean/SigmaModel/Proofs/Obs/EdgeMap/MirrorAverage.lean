module

public import SigmaModel.Proofs.Obs.EdgeMap.Choice
public import SigmaModel.Proofs.Obs.EdgeMap.TurnEstimates

/-! Averaging across the mirror pair, L6699–L6704 and L6936. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

open ObsEdgeLift

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

def siteReflect : SignedEquiv Lattice Lattice :=
  ⟨swapEquiv,fun _ => 1,by simp⟩

def edgeReflect : SignedEquiv (EdgeOf Lattice) (EdgeOf Lattice) :=
  ⟨reflectEdgeEquiv,fun _ => 1,by simp⟩

noncomputable def mirrorPull (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) :=
  signedPull edgeReflect edgeReflect K

theorem mirrorPull_apply (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) (e f : EdgeOf Lattice) :
    mirrorPull K e f = K (swapEdge e) (swapEdge f) := by
  change (1:ℝ)*1*K (swapEdge e) (swapEdge f) = _
  ring

theorem grad_reflect : signedPull edgeReflect siteReflect (gradKer unitStep) =
    gradKer unitStep := by
  funext e y
  change (1:ℝ)*1*gradKer unitStep (swapEdge e) (swapAxes y) = _
  simp only [one_mul]
  rcases e with ⟨x,i⟩
  change gradKer unitStep (swapAxes x,1-i) (swapAxes y) = gradKer unitStep (x,i) y
  have he : swapAxes (x+unitStep i) = swapAxes x+unitStep (1-i) := by
    rw [swap_add]
    congr 1
    fin_cases i <;> decide
  simp only [gradKer,← he,swapAxes_injective.eq_iff]
  split_ifs <;> rfl

theorem avg_reflect (g : StepGrid) :
    signedPull siteReflect siteReflect g.swapGrid.avg = g.avg := by
  funext Y x
  change (1:ℝ)*1*g.swapGrid.avg (swapAxes Y) (swapAxes x) = _
  simp only [one_mul,StepGrid.avg,StepGrid.swapGrid_mulVec,← swapAxes_sub,StepGrid.weight_swap]

theorem pred_reflect (H : Input A F c B) :
    signedPull siteReflect siteReflect (H.swap.g.pred H.swap.C) = H.g.pred H.C := by
  funext x Y
  change (1:ℝ)*1*H.g.swapGrid.pred (fun x y => H.C (swapAxes x) (swapAxes y))
    (swapAxes x) (swapAxes Y) = _
  rw [one_mul,one_mul,StepGrid.pred_swap,swapAxes_swapAxes,swapAxes_swapAxes]

theorem edgeKer_reflect (β : EdgeCoef) :
    signedPull edgeReflect edgeReflect (edgeKer β.swap) = edgeKer β := by
  funext e f
  change (1:ℝ)*1*edgeKer β.swap (swapEdge e) (swapEdge f) = _
  simp only [one_mul,reflect_edgeKer,swapEdge_twice]

theorem MapEquations.mirror {H : Input A F c B} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : MapEquations H.swap K) : MapEquations H (mirrorPull K) := by
  have hg := grad_reflect
  have hB := edgeKer_reflect H.β'
  have h1 := congrArg (signedPull edgeReflect siteReflect) h.first
  have h2 := congrArg (signedPull edgeReflect siteReflect) h.second
  change signedPull edgeReflect siteReflect
    (kerMul (kerT K) (gradKer unitStep)) =
      signedPull edgeReflect siteReflect (kerMul (gradKer unitStep) H.g.swapGrid.avg) at h1
  rw [← signedPull_mul,← signedPull_transpose,hg,← signedPull_mul,hg,avg_reflect] at h1
  change signedPull edgeReflect siteReflect
      (kerMul (kerMul K (edgeKer H.β'.swap)) (gradKer unitStep)) =
    signedPull edgeReflect siteReflect
      (kerMul (kerMul (edgeKer H.β.swap) (gradKer unitStep)) (H.swap.g.pred H.swap.C)) at h2
  rw [← signedPull_mul,← signedPull_mul,hB,hg,← signedPull_mul,← signedPull_mul,
    edgeKer_reflect,hg,pred_reflect] at h2
  exact ⟨signedPull_abs _ _ h.absBound,h1,h2⟩

theorem BlockCovariant.mirror {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : BlockCovariant g.swapGrid K) : BlockCovariant g (mirrorPull K) := by
  intro e f Z
  have he (t : Lattice) (e : EdgeOf Lattice) :
      swapEdge (edgeShift t e) = edgeShift (swapAxes t) (swapEdge e) := by
    simp only [edgeShift_apply,swapEdge,swap_add]
  simp only [mirrorPull_apply,he,← StepGrid.swapGrid_mulVec]
  exact h (swapEdge e) (swapEdge f) (swapAxes Z)

theorem MapEstimate.mirror {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a M : ℝ} (h : MapEstimate g.swapGrid K a M) : MapEstimate g (mirrorPull K) a M := by
  intro ds hds x i f
  simp only [mirrorPull_apply,swapEdge]
  change |latticeDiff ds (fun z => K (swapAxes z,1-i) (swapAxes f.1,1-f.2)) x| ≤ _
  have hs := latticeDiff_swap ds (fun z => K (z,1-i) (swapAxes f.1,1-f.2)) x
  change latticeDiff ds (fun z => K (swapAxes z,1-i) (swapAxes f.1,1-f.2)) x = _ at hs
  rw [hs]
  have he := h (ds.map (1-·)) (by simpa only [List.length_map] using hds)
    (swapAxes x) (1-i) (swapEdge f)
  simpa only [swapEdge,List.length_map,centreDist_swap,
    show g.swapGrid.side = g.side from rfl] using he

theorem mirror_turn_cancel (g : StepGrid) (e : EdgeOf Lattice) :
    (edgeTurn g.swapGrid.offset).equiv (swapEdge ((edgeTurn g.offset).equiv e)) =
      swapEdge e := by
  rcases e with ⟨x,i⟩
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl|rfl
  · change (quarterTurn (swapAxes (quarterTurn x+g.offset))+g.swapGrid.offset,1) =
      (swapAxes x,1)
    congr 1
    funext j
    fin_cases j <;> simp [swapAxes,quarterTurn,StepGrid.swapGrid]
  · change (quarterTurn (swapAxes (quarterTurn x-unitStep 0+g.offset))-
      unitStep 0+g.swapGrid.offset,0) = (swapAxes x,0)
    congr 1
    funext j
    have h0 : Matrix.vecHead (Matrix.vecTail (Pi.single (0:Fin 2) (1:ℤ))) = 0 := by decide
    fin_cases j <;> simp [swapAxes,quarterTurn,StepGrid.swapGrid,unitStep,h0]
    ring

theorem mirror_turn_fixed {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : turnPull g.swapGrid K = K) : turnPull g (mirrorPull K) = mirrorPull K := by
  funext e f
  have ht := congrFun (congrFun h (swapEdge ((edgeTurn g.offset).equiv e)))
    (swapEdge ((edgeTurn 0).equiv f))
  have hf := mirror_turn_cancel ({g with offset := 0}) f
  have hzero : ({g with offset := 0} : StepGrid).swapGrid.offset = 0 := by
    funext i
    fin_cases i <;> simp [StepGrid.swapGrid]
  rw [hzero] at hf
  change (edgeTurn 0).equiv (swapEdge ((edgeTurn 0).equiv f)) = swapEdge f at hf
  have hs (t : Lattice) (e : EdgeOf Lattice) :
      turnSign (swapEdge ((edgeTurn t).equiv e)).2 = turnSign e.2 := by
    rw [edgeTurn_apply,turnEdge_eq]
    change turnSign (1-(1-e.2)) = turnSign e.2
    congr 1
    omega
  change turnSign (swapEdge ((edgeTurn g.offset).equiv e)).2 *
    turnSign (swapEdge ((edgeTurn 0).equiv f)).2 *
    K ((edgeTurn g.swapGrid.offset).equiv (swapEdge ((edgeTurn g.offset).equiv e)))
      ((edgeTurn 0).equiv (swapEdge ((edgeTurn 0).equiv f))) = _ at ht
  rw [hs,hs,mirror_turn_cancel,hf] at ht
  change turnSign e.2*turnSign f.2*
    mirrorPull K ((edgeTurn g.offset).equiv e) ((edgeTurn 0).equiv f) = _
  rw [mirrorPull_apply,mirrorPull_apply]
  have he := (edgeTurn 0).sign_sq e
  have he' := (edgeTurn 0).sign_sq f
  change turnSign e.2*turnSign e.2=1 at he
  change turnSign f.2*turnSign f.2=1 at he'
  calc
    _ = turnSign e.2*turnSign f.2*
        (turnSign e.2*turnSign f.2*K (swapEdge e) (swapEdge f)) := by rw [← ht]
    _ = (turnSign e.2*turnSign e.2)*(turnSign f.2*turnSign f.2)*
      K (swapEdge e) (swapEdge f) := by ring
    _ = _ := by rw [he,he',one_mul,one_mul]

end SigmaModel.ObsEdgeMap
