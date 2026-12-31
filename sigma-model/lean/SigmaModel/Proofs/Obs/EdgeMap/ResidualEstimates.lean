module

public import SigmaModel.Proofs.Obs.EdgeMap.Convolution
public import SigmaModel.Proofs.Obs.EdgeMap.Data
public import SigmaModel.Proofs.Obs.EdgeMap.Metric
public import SigmaModel.Proofs.Obs.EdgeMap.InputAlgebra
public import SigmaModel.Proofs.Obs.EdgeMap.ScaledBounds

/-! Pointwise residual estimates through two fine differences (L963, L973). -/

public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- Taking a fine gradient increases the order of a fine difference by one. -/
theorem Input.grad_pred_diff (H : Input A F c B) (ds : List (Fin 2))
    (x : Lattice) (i : Fin 2) (Y : Lattice) :
    latticeDiff ds (fun z => kerMul (gradKer unitStep) (H.g.pred H.C) (z,i) Y) x =
      latticeDiff (i::ds) (fun z => H.g.pred H.C z Y) x := by
  simp_rw [kerMul_grad_left]
  rfl

/-- The input lifted gradient keeps the pointwise derivative estimate of the prediction. -/
theorem Input.fine_exp (H : Input A F c B) {a b : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hb : 0 ≤ b)
    (hP : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x Y,
      |latticeDiff ds (fun z => H.g.pred H.C z Y) x| ≤
        b / (H.g.side : ℝ)^ds.length *
          Real.exp (-a * (H.g.centreDist x Y / H.g.side)))
    (ds : List (Fin 2)) (hds : ds.length ≤ 2) (x : Lattice) (i : Fin 2) (Y : Lattice) :
    |latticeDiff ds (fun z => H.fine (z,i) Y) x| ≤
      (B*b) / (H.g.side : ℝ)^(ds.length+1) *
        Real.exp (-a * (H.g.centreDist x Y / H.g.side)) := by
  obtain ⟨M,hM⟩ := abs_bound_uniform H.grad_pred_abs
  rw [Input.fine, edgeConv_diff H.β _ (lift_abs (ha.trans hac) H.lift.bound) ds x i Y
    (fun e => hM e Y)]
  have hf (e : EdgeOf Lattice) (Z : Lattice) :
      |latticeDiff ds (fun z => kerMul (gradKer unitStep) (H.g.pred H.C) (z,e.2) Z) e.1| ≤
      b / (H.g.side : ℝ)^(ds.length+1) *
        Real.exp (-a * (H.g.centreDist e.1 Z / H.g.side)) := by
    rw [H.grad_pred_diff]
    exact hP (e.2::ds) (by simp; omega) e.1 Z
  have h :=
    left_product_pointwise (edgeKer H.β)
      (fun e Z => latticeDiff ds (fun z => kerMul (gradKer unitStep)
        (H.g.pred H.C) (z,e.2) Z) e.1)
      (fun e f => euclNorm (e.1-f.1)/H.g.side)
      (fun e Z => H.g.centreDist e.1 Z/H.g.side)
      (fun e Z => H.g.centreDist e.1 Z/H.g.side) ha (by positivity)
      (H.fine_lift_scaled ha hac) hf (fun e f Z => fine_triangle H.grid.lawful e.1 f.1 Z)
      (x,i) Y
  exact h.trans_eq (by ring)

/-- Fine differences pass through the output gradient multiplier. -/
theorem Input.pre_coarse_diff (H : Input A F c B) (hc : 0 ≤ c)
    (ds : List (Fin 2)) (x : Lattice) (i : Fin 2) (Y : Lattice) :
    latticeDiff ds (fun z => kerMul (preMap H.g) H.coarse (z,i) Y) x =
      kerMul (fun e f => latticeDiff ds (fun z => preMap H.g (z,e.2) f) e.1)
        H.coarse (x,i) Y := by
  obtain ⟨M,hM⟩ := abs_bound_uniform (preMap_abs H.grid)
  have hKa : AbsBound H.coarse := ((lift_abs hc H.lift'.bound).mul ObsTorus.grad_abs).2
  exact rightConv_diff (preMap H.g) H.coarse hKa ds x i Y hM

/-- The coarse lifted gradient is a bounded right multiplier of the preliminary map. -/
theorem Input.pre_coarse_exp (H : Input A F c B) {a : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hB : 0 ≤ B)
    (ds : List (Fin 2)) (hds : ds.length ≤ 2) (x : Lattice) (i : Fin 2) (Y : Lattice) :
    |latticeDiff ds (fun z => kerMul (preMap H.g) H.coarse (z,i) Y) x| ≤
      (B * (4 * Real.exp a) * (Real.exp (13*a) * max 1 (A (ds.length+2)))) /
        (H.g.side : ℝ)^(ds.length+1) *
        Real.exp (-a * (H.g.centreDist x Y / H.g.side)) := by
  let U : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
    fun e f => latticeDiff ds (fun z => preMap H.g (z,e.2) f) e.1
  let M : ℝ := Real.exp (13*a) * max 1 (A (ds.length+2)) / (H.g.side : ℝ)^(ds.length+1)
  have hK := H.coarse_weighted ha hac hB
  have hf (e f : EdgeOf Lattice) : |U e f| ≤
      M * Real.exp (-a * (H.g.centreDist e.1 f.1 / H.g.side)) :=
    preMap_exp_bound H.grid ha ds hds e.1 e.2 f
  have hh : |kerMul U H.coarse (x,i) Y| ≤
      (B * (4*Real.exp a))*M*Real.exp (-a*(H.g.centreDist x Y/H.g.side)) :=
    @right_product_pointwise (EdgeOf Lattice) (EdgeOf Lattice) Lattice U H.coarse
      (fun e f => H.g.centreDist e.1 f.1 / H.g.side)
      (fun f Z => euclNorm (f.1-Z)) (fun e Z => H.g.centreDist e.1 Z / H.g.side)
      a (B*(2*Real.exp a)) (B*(4*Real.exp a)) M ha (by dsimp [M]; positivity)
      hK hf (fun e f Z => coarse_triangle H.grid.lawful e.1 f.1 Z) (x,i) Y
  rw [H.pre_coarse_diff (ha.trans hac)]
  exact hh.trans_eq (by dsimp [M]; ring)

/-- The residual and both of its fine differences have the desired pointwise gains. -/
theorem Input.residual_exp (H : Input A F c B) {a b : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hP : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x Y,
      |latticeDiff ds (fun z => H.g.pred H.C z Y) x| ≤
        b / (H.g.side : ℝ)^ds.length *
          Real.exp (-a * (H.g.centreDist x Y / H.g.side)))
    (ds : List (Fin 2)) (hds : ds.length ≤ 2) (x : Lattice) (i : Fin 2) (Y : Lattice) :
    |latticeDiff ds (fun z => H.residual (z,i) Y) x| ≤
      (B*b + B * (4 * Real.exp a) * (Real.exp (13*a) * max 1 (A (ds.length+2)))) /
        (H.g.side : ℝ)^(ds.length+1) *
        Real.exp (-a * (H.g.centreDist x Y / H.g.side)) := by
  have h := PredictionArray.latticeDiff_sub ds (fun z => H.fine (z,i) Y)
    (fun z => kerMul (preMap H.g) H.coarse (z,i) Y) x
  change latticeDiff ds (fun z => H.residual (z,i) Y) x = _ at h
  rw [h]
  refine (abs_sub _ _).trans ((add_le_add (H.fine_exp ha hac hb hP ds hds x i Y)
    (H.pre_coarse_exp ha hac hB ds hds x i Y)).trans_eq ?_)
  ring

/-- One residual constant works for every grid and both fine differences. -/
theorem residual_uniform (A : ℕ → ℝ) (F : FormClass) {a b c B : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hB : 0 < B) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ H : Input A F c B,
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x Y,
        |latticeDiff ds (fun z => H.g.pred H.C z Y) x| ≤
          b / (H.g.side : ℝ)^ds.length *
            Real.exp (-a*(H.g.centreDist x Y/H.g.side))) →
      ∀ ds : List (Fin 2), ds.length ≤ 2 → ∀ x i Y,
        |latticeDiff ds (fun z => H.residual (z,i) Y) x| ≤
          M / (H.g.side : ℝ)^(ds.length+1) *
            Real.exp (-a*(H.g.centreDist x Y/H.g.side)) := by
  let U := max 1 (max (A 2) (max (A 3) (A 4)))
  let M := B*b + B*(4*Real.exp a)*(Real.exp (13*a)*U)
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro H hP ds hds x i Y
  have hAu : max 1 (A (ds.length+2)) ≤ U := by
    apply max_le (le_max_left _ _)
    have he : ds.length = 0 ∨ ds.length = 1 ∨ ds.length = 2 := by omega
    rcases he with h | h | h
    · rw [h]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [h]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [h]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine (H.residual_exp ha hac hB.le hb.le hP ds hds x i Y).trans ?_
  dsimp only [M]
  gcongr

end SigmaModel.ObsEdgeMap
