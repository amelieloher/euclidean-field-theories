module

public import SigmaModel.Proofs.Obs.Grid.GridInstances
public import SigmaModel.Statements.Obs.Edges
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Obs.Trace.Rows
public import SigmaModel.Proofs.Spin.SameAncestor.RowCalculus

/-! Uniform free-tower data for the common-centre argument L3717–L3738. -/

public section

namespace SigmaModel.SpinSameAncestor

open ObsTrace ObsFold

/-- Regular auxiliary maps and row bounds for every ordinary free tower of the given class.
The rate and all bounds precede the individual tower and level. -/
theorem tower_data (hIso : Isometry.Stmt) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ (Agrid : ℕ → ℝ) (c₀ c B a R : ℝ) (L₀ : ℕ),
      0 < c₀ ∧ 0 < c ∧ 0 < B ∧ 0 < a ∧ 0 < R ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      (ordinaryGrid φ L).IsRegular Agrid ∧
      ∀ (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
        (∀ i, IsForm F (κ i)) → IsFreeTower (fun _ => ordinaryGrid φ L) κ C →
        (∀ i, ∃ (O : StepOps Lattice Lattice) (ε ε' : EdgeCoef),
          O.IsRegularStep (ordinaryGrid φ L) Agrid F c₀ c B (κ i) (C i) ε ε') ∧
        ∀ k i x, StarLe a (ancestor (fun _ => ordinaryGrid φ L) k x i)
          (predChain (fun _ => ordinaryGrid φ L) C k i x) R ∧
          HasSum (predChain (fun _ => ordinaryGrid φ L) C k i x) 1 := by
  obtain ⟨Agrid,Lg,hg⟩ := GridInstances.proof φ hφ
  obtain ⟨c₀,c,B,Li,root,step,hc₀,_,hc,hB,hroot,_,hstep,_,_⟩ := hIso Agrid F
  obtain ⟨a,R,Lr,ha,hR,_,hr⟩ := TraceRows.proof Agrid F
  obtain ⟨ap,Bp,Lp,hap,_,hpred⟩ := Prediction.proof Agrid F
  let L₀ := max 3 (max Lg (max Li (max Lr Lp)))
  refine ⟨Agrid,c₀,c,B,a,R,L₀,hc₀,hc,hB,ha,hR,le_max_left _ _,?_⟩
  intro L hL
  have hlarge : Lg ≤ L ∧ Li ≤ L ∧ Lr ≤ L ∧ Lp ≤ L := by
    have h := (le_max_right _ _).trans hL
    simpa only [max_le_iff] using h
  let g := ordinaryGrid φ L
  have hreg := (hg L hlarge.1).1
  refine ⟨hreg,?_⟩
  intro κ C hκ ht
  constructor
  · intro i
    have hout : IsForm F (g.nextForm (C i)) := by rw [← ht.next i]; exact hκ (i+1)
    obtain ⟨hs,he,hb,hcov,_⟩ := hstep g false (κ i) (C i) hreg hlarge.2.1
      (hκ i) hout (ht.cov i) (by simp)
    exact ⟨step false g (κ i) (C i),root (κ i),root (g.nextForm (C i)),
      ⟨hreg,hκ i,hout,ht.cov i,(hroot _ (hκ i)).1,(hroot _ hout).1,
        hs,he,hb,hcov⟩⟩
  · intro k i x
    have hp (i : ℕ) := hpred g hreg hlarge.2.2.2 (κ i) (C i) (hκ i) (ht.cov i)
    have hAbs (i : ℕ) : AbsBound (g.pred (C i)) := by
      apply AbsBound.of_weighted hap.le (d := fun x Y => g.centreDist x Y / g.side)
      · intro x Y
        unfold StepGrid.centreDist
        positivity
      · simpa only [latticeDiff, List.length_nil, pow_zero, div_one] using (hp i).1 [] (by simp)
    exact ⟨hr (fun _ => g) κ C (fun i => ⟨hreg,hlarge.2.2.1,hκ i⟩) ht k i x,
      SpinCommonRows.chain_mass hAbs (fun i => (hp i).2.1) k i x⟩

end SigmaModel.SpinSameAncestor
