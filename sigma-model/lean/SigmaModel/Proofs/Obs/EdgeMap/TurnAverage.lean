module

public import SigmaModel.Proofs.Obs.EdgeMap.TurnGeometry
public import SigmaModel.Proofs.Obs.EdgeMap.Mean

/-! Square averaging of the edge map, L984. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

open ObsEdgeLift

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

noncomputable def turnPull (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) :=
  signedPull (edgeTurn g.offset) (edgeTurn 0) K

theorem turnPull_apply (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ)
    (e f : EdgeOf Lattice) :
    turnPull g K e f = turnSign e.2*turnSign f.2*
      K ((turnEdge e).1+g.offset,(turnEdge e).2) (turnEdge f) := by
  change turnSign e.2*turnSign f.2*
      K ((turnEdge e).1+g.offset,(turnEdge e).2) ((turnEdge f).1+0,(turnEdge f).2) = _
  rw [add_zero,Prod.eta]

theorem MapEquations.turn {H : Input A F c B} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : MapEquations H K) : MapEquations H (turnPull H.g K) := by
  have hD := grad_turn H.g.offset
  have hD' := grad_turn 0
  have hB := edgeKer_turn H.lift'.turn 0
  have hW : signedPull (edgeTurn H.g.offset) (siteTurn 0)
      (kerMul (kerMul (edgeKer H.β) (gradKer unitStep)) (H.g.pred H.C)) =
        kerMul (kerMul (edgeKer H.β) (gradKer unitStep)) (H.g.pred H.C) := by
    rw [← signedPull_mul,← signedPull_mul,edgeKer_turn H.lift.turn,hD,H.pred_turn]
  obtain ⟨h1,h2⟩ := map_identity_pull (edgeTurn H.g.offset) (edgeTurn 0)
    (siteTurn H.g.offset) (siteTurn 0) K _ _ H.g.avg _ (edgeKer H.β')
    hD hD' (avg_turn H.grid) hW hB h.first h.second
  exact ⟨signedPull_abs _ _ h.absBound,h1,h2⟩

/-- Two quarter turns reverse the edge base relative to the centre of rotation. -/
theorem edgeTurn_twice (t : Lattice) (e : EdgeOf Lattice) :
    (edgeTurn t).equiv ((edgeTurn t).equiv e) =
      (-e.1+quarterTurn t+t-unitStep e.2,e.2) := by
  rcases e with ⟨x,i⟩
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl|rfl
  · change (quarterTurn (quarterTurn x+t)-unitStep 0+t,0) = _
    rw [quarter_add,FreeStep.quarterTurn_twice]
    congr 1
    abel
  · change (quarterTurn (quarterTurn x-unitStep 0+t)+t,1) = _
    rw [quarter_add,quarter_sub,FreeStep.quarterTurn_twice]
    have h0 : quarterTurn (unitStep 0) = unitStep 1 := by decide
    rw [h0]
    congr 1
    abel

theorem turnPull_twice (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ)
    (e f : EdgeOf Lattice) :
    turnPull g (turnPull g K) e f =
      K (-e.1+quarterTurn g.offset+g.offset-unitStep e.2,e.2) (-f.1-unitStep f.2,f.2) := by
  change turnSign e.2*turnSign f.2*
    (turnSign ((edgeTurn g.offset).equiv e).2*turnSign ((edgeTurn 0).equiv f).2*
      K ((edgeTurn g.offset).equiv ((edgeTurn g.offset).equiv e))
        ((edgeTurn 0).equiv ((edgeTurn 0).equiv f))) = _
  rw [edgeTurn_twice,edgeTurn_twice]
  have h0 : quarterTurn (0:Lattice) = 0 := by funext i; fin_cases i <;> rfl
  rw [h0,add_zero,add_zero]
  have hsign (t : Lattice) (e : EdgeOf Lattice) :
      turnSign ((edgeTurn t).equiv e).2 = -turnSign e.2 := by
    rcases e with ⟨x,i⟩
    rw [edgeTurn_apply,turnEdge_eq]
    change turnSign (1-i) = -turnSign i
    fin_cases i <;> norm_num [turnSign]
  simp only [hsign]
  have h1 := (edgeTurn 0).sign_sq e
  have h2 := (edgeTurn 0).sign_sq f
  change turnSign e.2*turnSign e.2=1 at h1
  change turnSign f.2*turnSign f.2=1 at h2
  calc
    _ = (turnSign e.2*turnSign e.2)*(turnSign f.2*turnSign f.2)*
      K (-e.1+quarterTurn g.offset+g.offset-unitStep e.2,e.2) (-f.1-unitStep f.2,f.2) := by ring
    _ = _ := by rw [h1,h2,one_mul,one_mul]

theorem turnPull_four (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) :
    turnPull g (turnPull g (turnPull g (turnPull g K))) = K := by
  funext e f
  rw [turnPull_twice,turnPull_twice]
  congr 1
  · change (-(-e.1+quarterTurn g.offset+g.offset-unitStep e.2)+quarterTurn g.offset+
      g.offset-unitStep e.2,e.2) = e
    rw [← Prod.eta e]
    congr 1
    abel
  · change (-(-f.1-unitStep f.2)-unitStep f.2,f.2) = f
    rw [← Prod.eta f]
    congr 1
    abel

noncomputable def turnAverage (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) :=
  mean (mean K (turnPull g (turnPull g K)))
    (mean (turnPull g K) (turnPull g (turnPull g (turnPull g K))))

theorem turnAverage_fixed (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) :
    turnPull g (turnAverage g K) = turnAverage g K := by
  unfold turnAverage turnPull
  simp only [signedPull_mean]
  change mean (mean (turnPull g K) (turnPull g (turnPull g (turnPull g K))))
      (mean (turnPull g (turnPull g K)) (turnPull g (turnPull g (turnPull g (turnPull g K))))) =
    turnAverage g K
  rw [turnPull_four]
  funext e f
  simp only [mean,turnAverage]
  ring

theorem MapEquations.turnAverage {H : Input A F c B} (hc : 0 ≤ c)
    {K : EdgeOf Lattice → EdgeOf Lattice → ℝ} (h : MapEquations H K) :
    MapEquations H (turnAverage H.g K) :=
  (h.mean hc h.turn.turn).mean hc (h.turn.mean hc h.turn.turn.turn)

def BlockCovariant (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) : Prop :=
  ∀ e f Z, K (edgeShift (g.mat *ᵥ Z) e) (edgeShift Z f) = K e f

theorem BlockCovariant.turn {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : BlockCovariant g K) : BlockCovariant g (turnPull g K) := by
  intro e f Z
  have ht (t : Lattice) (e : EdgeOf Lattice) :
      (edgeTurn t).equiv (edgeShift Z e) =
        edgeShift (quarterTurn Z) ((edgeTurn t).equiv e) := by
    simp only [edgeTurn_apply,edgeShift_apply,turnEdge_eq,quarter_add]
    congr 1
    abel
  have hs : (edgeTurn g.offset).equiv (edgeShift (g.mat *ᵥ Z) e) =
      edgeShift (g.mat *ᵥ quarterTurn Z) ((edgeTurn g.offset).equiv e) := by
    simp only [edgeTurn_apply,edgeShift_apply,turnEdge_eq,quarter_add,quarter_mat]
    congr 1
    abel
  change turnSign e.2*turnSign f.2*
    K ((edgeTurn g.offset).equiv (edgeShift (g.mat *ᵥ Z) e))
      ((edgeTurn 0).equiv (edgeShift Z f)) = _
  rw [hs,ht,h]
  rfl

theorem BlockCovariant.mean {g : StepGrid} {K L : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hK : BlockCovariant g K) (hL : BlockCovariant g L) : BlockCovariant g (mean K L) := by
  intro e f Z
  change (K (edgeShift (g.mat *ᵥ Z) e) (edgeShift Z f)+
    L (edgeShift (g.mat *ᵥ Z) e) (edgeShift Z f))/2 = (K e f+L e f)/2
  rw [hK e f Z,hL e f Z]

theorem BlockCovariant.turnAverage {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : BlockCovariant g K) : BlockCovariant g (turnAverage g K) :=
  (h.mean h.turn.turn).mean (h.turn.mean h.turn.turn.turn)

end SigmaModel.ObsEdgeMap
