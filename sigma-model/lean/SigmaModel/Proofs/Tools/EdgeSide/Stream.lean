module

public import SigmaModel.Proofs.Obs.EdgeMap.Gamma

/-! Stream differences at fixed side, L970–L973 and L6804. -/

public section

namespace SigmaModel.Tools.EdgeSide

open ObsEdgeMap ObsFold

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

private theorem ray_summable (H : Input A F c B) (hc : 0 ≤ c) (x Y : Lattice) :
    Summable (fun n : ℕ => H.residual (x + Pi.single 0 ((n : ℤ) + 1),1) Y) := by
  have hf : AbsBound H.fine := ((lift_abs hc H.lift.bound).mul H.grad_pred_abs).2
  have hco : AbsBound H.coarse := ((lift_abs hc H.lift'.bound).mul ObsTorus.grad_abs).2
  have hp := (preMap_abs H.grid).mul hco
  have hs := ((hf.col Y).of_norm).sub (((hp.2.col Y).of_norm))
  change Summable (fun e => H.residual e Y) at hs
  apply hs.comp_injective
  intro m n h
  have he := congrFun (congrArg Prod.fst h) 0
  simp only [Pi.add_apply, Pi.single_eq_same, add_right_inj] at he
  omega

/-- A comparison of residual columns gives a comparison of their streams at half the rate. -/
theorem stream_diff_of_residual {H₁ H₂ : Input A F c B}
    (hc : 0 ≤ c) {a M t : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hR : ∀ e Y, |H₁.residual e Y - H₂.residual e Y| ≤
      M*t*Real.exp (-a*(H₁.g.centreDist e.1 Y/H₁.g.side))) (x Y : Lattice) :
    |H₁.Γ x Y - H₂.Γ x Y| ≤
      (M*H₁.g.side*(1+2/a)*Real.exp (a/2))*t*
        Real.exp (-(a/2)*(H₁.g.centreDist x Y/H₁.g.side)) := by
  let u z := H₁.residual (z,0) Y - H₂.residual (z,0) Y
  let v z := H₁.residual (z,1) Y - H₂.residual (z,1) Y
  have hs : (0 : ℝ) < H₁.g.side := by exact_mod_cast H₁.grid.lawful.side_pos
  have hb (i : Fin 2) (z : Lattice) :
      |H₁.residual (z,i) Y - H₂.residual (z,i) Y| ≤
        (M*H₁.g.side*t)/H₁.g.side*Real.exp (-a*(H₁.g.centreDist z Y/H₁.g.side)) := by
    rw [show M*(H₁.g.side : ℝ)*t/H₁.g.side = M*t by field_simp]
    exact hR (z,i) Y
  have hdiv (z : Lattice) :
      u (z-unitStep 0) - u z + v (z-unitStep 1) - v z = 0 := by
    dsimp [u,v]
    linarith only [H₁.residual_div hc z Y, H₂.residual_div hc z Y]
  have h := (scaled_stream_spec H₁.grid.lawful ha
    (show 0 ≤ M*H₁.g.side*t by positivity) u v Y (hb 0) (hb 1) hdiv).2.2 x
  have he : H₁.Γ x Y - H₂.Γ x Y = stream v x := by
    unfold Input.Γ stream
    exact ((ray_summable H₁ hc x Y).tsum_sub (ray_summable H₂ hc x Y)).symm
  rw [he]
  exact h.trans_eq (by ring)

end SigmaModel.Tools.EdgeSide
