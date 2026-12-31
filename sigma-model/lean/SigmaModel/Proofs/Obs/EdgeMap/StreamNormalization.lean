module

public import SigmaModel.Proofs.Obs.EdgeMap.ResidualMoment
public import SigmaModel.Proofs.Obs.EdgeMap.Gamma
public import SigmaModel.Proofs.Obs.EdgeMap.Pointwise

/-! Zero row charge of the stream, L965–L975. -/

public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- Summing the rows of a product may be done in either order. -/
theorem kerMul_row_zero {X Y Z : Type} {K : X → Y → ℝ} {P : Y → Z → ℝ}
    (hK : AbsBound K) (hP : AbsBound P) (hz : ∀ y, (∑' z, P y z) = 0)
    (x : X) : HasSum (kerMul K P x) 0 := by
  have hs : Summable (Function.uncurry fun y z => K x y * P y z) :=
    (hK.rowProduct hP x).of_norm
  have hy : Summable (fun z => ∑' y, K x y * P y z) := hs.prod_symm.prod
  have he : (∑' z, ∑' y, K x y * P y z) = 0 := by
    rw [Summable.tsum_comm (f := fun y z => K x y * P y z) hs]
    simp only [tsum_mul_left,hz,mul_zero,tsum_zero]
  rw [← he]
  exact hy.hasSum

theorem grad_mass_zero (e : EdgeOf Lattice) : (∑' y, gradKer unitStep e y) = 0 := by
  have h := kerMul_grad_left (fun (_ : Lattice) (_ : Unit) => (1:ℝ)) e ()
  simpa only [kerMul,mul_one,sub_self] using h

theorem Input.residual_row_zero (H : Input A F c B) (hc : 0 ≤ c)
    (hP : ∀ x, HasSum (H.g.pred H.C x) 1) (e : EdgeOf Lattice) :
    HasSum (H.residual e) 0 := by
  have hD := ObsTorus.grad_abs
  have hf (e : EdgeOf Lattice) :
      (∑' Y, kerMul (gradKer unitStep) (H.g.pred H.C) e Y) = 0 := by
    simp_rw [kerMul_grad_left]
    rw [((hP _).summable).tsum_sub (hP _).summable, (hP _).tsum_eq, (hP _).tsum_eq]
    ring
  have h₁ := kerMul_row_zero (lift_abs hc H.lift.bound) H.grad_pred_abs hf e
  have h₂ := kerMul_row_zero (lift_abs hc H.lift'.bound) hD grad_mass_zero
  have h₃ := kerMul_row_zero (preMap_abs H.grid)
    ((lift_abs hc H.lift'.bound).mul hD).2 (fun f => (h₂ f).tsum_eq) e
  have hh := h₁.sub h₃
  rw [sub_self] at hh
  exact hh.congr_fun (fun _ => rfl)

theorem Input.residual_column_zero (H : Input A F c B) (hc : 0 < c)
    {a b : ℝ} (ha : 0 < a) (hac : a ≤ c) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hP : ∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x Y,
      |latticeDiff ds (fun z => H.g.pred H.C z Y) x| ≤
        b / (H.g.side : ℝ)^ds.length*Real.exp (-a*(H.g.centreDist x Y/H.g.side))) :
    (∑' x : Lattice, (x 0 : ℝ)*H.residual (x,1) 0) = 0 := by
  have hp := coarse_column_moments H.grid.lawful ha hb
    (fun x => H.g.pred H.C x 0) 0 (fun x => by
      simpa [latticeDiff] using hP [] (by simp) x 0)
  have hf := coarse_column_moments H.grid.lawful ha (by positivity :
    0 ≤ B*b/H.g.side) (fun x => H.fine (x,1) 0) 0 (fun x => by
      simpa [latticeDiff] using H.fine_exp ha.le hac hb hP [] (by simp) x 1 0)
  have hg := coarse_column_moments H.grid.lawful ha (by positivity :
    0 ≤ B*(4*Real.exp a)*(Real.exp (13*a)*max 1 (A 2))/H.g.side)
    (fun x => kerMul (preMap H.g) H.coarse (x,1) 0) 0 (fun x => by
      simpa [latticeDiff] using H.pre_coarse_exp ha.le hac hB [] (by simp) x 1 0)
  have hs : Summable (fun x : Lattice => (x 0 : ℝ)*H.fine (x,1) 0) := by
    apply Summable.of_norm
    exact hf.2 0
  have ht : Summable (fun x : Lattice => (x 0 : ℝ)*kerMul (preMap H.g) H.coarse (x,1) 0) := by
    apply Summable.of_norm
    exact hg.2 0
  simp only [Input.residual,mul_sub]
  rw [hs.tsum_sub ht,H.fine_moment hc hp.1 (hp.2 0),H.pre_coarse_moment hc,sub_self]

/-- A single residual moment, together with the curl equation and block
covariance, enforces vanishing stream charge at every fine site. -/
theorem Input.Γ_mass_zero (H : Input A F c B) (hc : 0 ≤ c)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hR : ∀ x i Y, |H.residual (x,i) Y| ≤
      M/H.g.side*Real.exp (-a*(H.g.centreDist x Y/H.g.side)))
    (hr : ∀ e, HasSum (H.residual e) 0)
    (hm : (∑' x : Lattice, (x 0 : ℝ)*H.residual (x,1) 0) = 0) :
    ∀ x, HasSum (H.Γ x) 0 := by
  let d := M*(1+2/a)*Real.exp (a/2)
  have hs (Y : Lattice) := H.Γ_spec hc ha hM hR Y
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hG (x : Lattice) : Summable (H.Γ x) := by
    apply Summable.of_norm
    exact ((coarse_exp_sum H.grid.lawful (half_pos ha) x).1.mul_left d).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun Y => by
        rw [Real.norm_eq_abs]; exact (hs Y).2.2 x)
  have hcol := coarse_column_moments H.grid.lawful (half_pos ha) hd
    (fun x => H.Γ x 0) 0 (hs 0).2.2
  have hf : Summable (fun x => H.Γ x 0) := by
    apply Summable.of_norm
    exact hcol.1
  have hfm : Summable (fun x : Lattice => H.Γ x 0 * (x 0 : ℝ)) := by
    apply Summable.of_norm
    simp only [Real.norm_eq_abs,mul_comm (H.Γ _ 0)]
    exact hcol.2 0
  have hcol0 : HasSum (fun x => H.Γ x 0) 0 := by
    have h := backward_moment_mass (fun x => H.Γ x 0) 0 hf hfm
    simp only [(hs 0).2.1] at h
    have he : (∑' x : Lattice, H.residual (x,1) 0*(x 0 : ℝ)) = 0 := by
      simpa only [mul_comm (H.residual _ _)] using hm
    rw [he] at h
    exact h.symm ▸ hf.hasSum
  have hdiff (x : Lattice) (i : Fin 2) :
      (∑' Y, (H.Γ (x-unitStep i) Y-H.Γ x Y)) = 0 := by
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl|rfl
    · have he (Y : Lattice) := (hs Y).2.1 x
      simp_rw [he]
      exact (hr (x,1)).tsum_eq
    · have he (Y : Lattice) : H.Γ (x-unitStep 1) Y-H.Γ x Y =
          -H.residual (x,0) Y := by linarith [(hs Y).1 x]
      simp_rw [he]
      rw [tsum_neg]
      exact neg_eq_zero.mpr (hr (x,0)).tsum_eq
  intro x
  have h := stream_mass_zero_of_column H.grid.lawful H.Γ hG H.stream_translate hdiff hcol0 x
  exact h ▸ (hG x).hasSum

end SigmaModel.ObsEdgeMap
