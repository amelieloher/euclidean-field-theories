module

public import SigmaModel.Proofs.Obs.EdgeMap.Gamma
public import SigmaModel.Proofs.Obs.EdgeMap.CoarsePaths
public import SigmaModel.Proofs.Obs.EdgeMap.SumDiff
public import SigmaModel.Proofs.Obs.EdgeMap.Translations

/-! The coarse path solution of the stream divergence equation, L975–L980. -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

open scoped Matrix

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- Route the stream charge from the normalized prediction partition. -/
noncomputable def Input.J (H : Input A F c B) (x : Lattice) (f : EdgeOf Lattice) : ℝ :=
  pathSum (fun Z Y => H.g.pred H.C x Z * H.Γ x Y) f

/-- The path sum respects block translations. -/
theorem Input.J_translate (H : Input A F c B) (x : Lattice) (f : EdgeOf Lattice) (t : Lattice) :
    H.J (x+H.g.mat *ᵥ t) (f.1+t,f.2) = H.J x f := by
  let e := (Equiv.addRight t).prodCongr (Equiv.addRight t)
  unfold Input.J pathSum
  rw [← e.tsum_eq]
  apply tsum_congr
  rintro ⟨Z,Y⟩
  change H.g.pred H.C (x+H.g.mat *ᵥ t) (Z+t) *
      H.Γ (x+H.g.mat *ᵥ t) (Y+t) * pathCharge (Z+t) (Y+t) (f.1+t,f.2) = _
  rw [H.pred_translate,H.stream_translate,pathCharge_translate]

/-- Fine differences pass under the absolutely convergent coarse path sum. -/
theorem Input.J_diff_eq (H : Input A F c B) (ds : List (Fin 2)) (x : Lattice)
    (f : EdgeOf Lattice)
    (hs : ∀ x, Summable (fun p : Lattice × Lattice =>
      H.g.pred H.C x p.1 * H.Γ x p.2 * pathCharge p.1 p.2 f)) :
    latticeDiff ds (fun z => H.J z f) x =
      pathSum (fun Z Y => latticeDiff ds (fun z => H.g.pred H.C z Z * H.Γ z Y) x) f := by
  unfold Input.J pathSum
  rw [latticeDiff_tsum_real ds _ hs]
  apply tsum_congr
  intro p
  exact latticeDiff_mul_const ds (fun z => H.g.pred H.C z p.1*H.Γ z p.2)
    (pathCharge p.1 p.2 f) x

/-- The path solution retains the two fine derivative gains of its inputs. -/
theorem Input.J_exp (H : Input A F c B) {a s b d : ℝ} (ha : 0 < a)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hP : ∀ ds : List (Fin 2), ds.length ≤ 2 → ∀ x Y,
      |latticeDiff ds (fun z => H.g.pred H.C z Y) x| ≤
        b*s^ds.length*Real.exp (-a*(H.g.centreDist x Y/H.g.side)))
    (hG : ∀ ds : List (Fin 2), ds.length ≤ 2 → ∀ x Y,
      |latticeDiff ds (fun z => H.Γ z Y) x| ≤
        d*s^ds.length*Real.exp (-a*(H.g.centreDist x Y/H.g.side)))
    (ds : List (Fin 2)) (hds : ds.length ≤ 2) (x : Lattice) (f : EdgeOf Lattice) :
    |latticeDiff ds (fun z => H.J z f) x| ≤
      (2*Real.exp a)^2*b*d*(4/a)*
        (Real.exp (a/4) * ∑' y : Lattice, Real.exp (-(a/4)*euclNorm y))^2 *
        s^ds.length*Real.exp (-(a/10)*(H.g.centreDist x f.1/H.g.side)) := by
  have hW (es : List (Fin 2)) (hes : es.length ≤ 2) (x Z Y : Lattice) :
      |latticeDiff es (fun z => H.g.pred H.C z Z * H.Γ z Y) x| ≤
        (2*Real.exp a)^es.length*b*d*s^es.length *
          Real.exp (-a*(H.g.centreDist x Z/H.g.side+H.g.centreDist x Y/H.g.side)) := by
    have hh := product_diff_exp H.grid.lawful ha.le hs Z Y es
      (fun z => H.g.pred H.C z Z) (fun z => H.Γ z Y) hb hd
      (fun l hl z => hP l (hl.trans hes) z Z)
      (fun l hl z => hG l (hl.trans hes) z Y) x
    refine hh.trans_eq ?_
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hsum (z : Lattice) : Summable (fun p : Lattice × Lattice =>
      H.g.pred H.C z p.1 * H.Γ z p.2 * pathCharge p.1 p.2 f) := by
    have hh := (pathSum_bound H.grid.lawful ha (M := b*d) (by positivity)
      z (fun Z Y => H.g.pred H.C z Z * H.Γ z Y) (fun Z Y => by
        simpa only [latticeDiff, List.length_nil, pow_zero, mul_one, one_mul] using
          hW [] (by simp) z Z Y) f).1
    exact hh.of_norm
  rw [H.J_diff_eq ds x f hsum]
  have hh := (pathSum_bound H.grid.lawful ha (by positivity : 0 ≤
      (2*Real.exp a)^ds.length*b*d*s^ds.length)
      x (fun Z Y => latticeDiff ds (fun z => H.g.pred H.C z Z * H.Γ z Y) x)
      (hW ds hds x) f).2
  refine hh.trans ?_
  have hp : (2*Real.exp a)^ds.length ≤ (2*Real.exp a)^2 := by
    apply pow_le_pow_right₀ _ hds
    have h := Real.one_le_exp ha.le
    linarith
  calc
    _ ≤ (2*Real.exp a)^2*b*d*s^ds.length*(4/a)*
        (Real.exp (a/4) * ∑' y : Lattice, Real.exp (-(a/4)*euclNorm y))^2*
        Real.exp (-(a/10)*(H.g.centreDist x f.1/H.g.side)) := by gcongr
    _ = _ := by ring

end SigmaModel.ObsEdgeMap
