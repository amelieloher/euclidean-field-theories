module

public import SigmaModel.Proofs.Obs.EdgeMap.ResidualEstimates
public import SigmaModel.Proofs.Obs.EdgeMap.StreamScale
public import SigmaModel.Proofs.Obs.EdgeMap.ProductDiff

/-! The localized stream function of each residual column, L970–L973. -/

public section

namespace SigmaModel.ObsEdgeMap

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

theorem Input.Γ_spec (H : Input A F c B) (hc : 0 ≤ c) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M)
    (hR : ∀ x i Y, |H.residual (x,i) Y| ≤
      M / H.g.side * Real.exp (-a*(H.g.centreDist x Y / H.g.side))) (Y : Lattice) :
    (∀ x, H.Γ x Y - H.Γ (x-unitStep 1) Y = H.residual (x,0) Y) ∧
    (∀ x, H.Γ (x-unitStep 0) Y - H.Γ x Y = H.residual (x,1) Y) ∧
    ∀ x, |H.Γ x Y| ≤ M*(1+2/a)*Real.exp (a/2) *
      Real.exp (-(a/2)*(H.g.centreDist x Y/H.g.side)) :=
  scaled_stream_spec H.grid.lawful ha hM (fun x => H.residual (x,0) Y)
    (fun x => H.residual (x,1) Y) Y (fun x => hR x 0 Y) (fun x => hR x 1 Y)
    (fun x => H.residual_div hc x Y)

private theorem latticeDiff_neg_real (ds : List (Fin 2)) (f : Lattice → ℝ)
    (x : Lattice) : latticeDiff ds (fun z => -f z) x = -latticeDiff ds f x := by
  induction ds generalizing f with
  | nil => rfl
  | cons i ds ih =>
    simp only [latticeDiff]
    have he : (fun z => -f (z+unitStep i) - -f z) =
        fun z => -(f (z+unitStep i)-f z) := by funext z; ring
    rw [he, ih]

/-- Each nonempty difference of the stream is a translated difference of the residual. -/
theorem Input.Γ_diff_abs (H : Input A F c B) (Y : Lattice)
    (h1 : ∀ x, H.Γ x Y - H.Γ (x-unitStep 1) Y = H.residual (x,0) Y)
    (h0 : ∀ x, H.Γ (x-unitStep 0) Y - H.Γ x Y = H.residual (x,1) Y)
    (i : Fin 2) (ds : List (Fin 2)) (x : Lattice) :
    |latticeDiff (i::ds) (fun z => H.Γ z Y) x| =
      |latticeDiff ds (fun z => H.residual (z,1-i) Y) (unitStep i+x)| := by
  by_cases hi : i = 0
  · subst i
    have he : (fun z => H.Γ (z+unitStep 0) Y - H.Γ z Y) =
        fun z => -H.residual (unitStep 0+z,1) Y := by
      funext z
      have hh := h0 (z+unitStep 0)
      rw [add_sub_cancel_right] at hh
      rw [add_comm (unitStep 0) z]
      linarith
    simp only [latticeDiff, he, latticeDiff_neg_real, abs_neg, sub_zero]
    exact congrArg abs (PredictionArray.latticeDiff_translate ds
      (fun z => H.residual (z,1) Y) x (unitStep 0))
  · have hi' : i = 1 := by omega
    subst i
    have he : (fun z => H.Γ (z+unitStep 1) Y - H.Γ z Y) =
        fun z => H.residual (unitStep 1+z,0) Y := by
      funext z
      have hh := h1 (z+unitStep 1)
      rw [add_sub_cancel_right] at hh
      rw [add_comm (unitStep 1) z]
      exact hh
    simp only [latticeDiff, he, sub_self]
    exact congrArg abs (PredictionArray.latticeDiff_translate ds
      (fun z => H.residual (z,0) Y) x (unitStep 1))

/-- The stream and its first two fine differences have uniform scaled bounds. -/
theorem Input.Γ_exp (H : Input A F c B) (hc : 0 ≤ c) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M)
    (hR : ∀ ds : List (Fin 2), ds.length ≤ 2 → ∀ x i Y,
      |latticeDiff ds (fun z => H.residual (z,i) Y) x| ≤
        M / (H.g.side : ℝ)^(ds.length+1)*Real.exp (-a*(H.g.centreDist x Y/H.g.side)))
    (ds : List (Fin 2)) (hds : ds.length ≤ 2) (x Y : Lattice) :
    |latticeDiff ds (fun z => H.Γ z Y) x| ≤
      M*(1+2/a)*Real.exp a/(H.g.side : ℝ)^ds.length *
        Real.exp (-(a/2)*(H.g.centreDist x Y/H.g.side)) := by
  have hR0 (z : Lattice) (j : Fin 2) (Z : Lattice) :
      |H.residual (z,j) Z| ≤ M/H.g.side*Real.exp (-a*(H.g.centreDist z Z/H.g.side)) := by
    simpa only [latticeDiff, List.length_nil, zero_add, pow_one] using hR [] (by simp) z j Z
  obtain ⟨h1,h0,hg⟩ := H.Γ_spec hc ha hM hR0 Y
  cases ds with
  | nil =>
    simp only [latticeDiff, List.length_nil, pow_zero, div_one]
    exact (hg x).trans (by gcongr; linarith)
  | cons i ds =>
    rw [H.Γ_diff_abs Y h1 h0]
    have hd : (ds.length+1) ≤ 2 := by simpa using hds
    have h := hR ds (by omega) (unitStep i+x) (1-i) Y
    simp only [List.length_cons]
    have he : Real.exp (-a*(H.g.centreDist (unitStep i+x) Y/H.g.side)) ≤
        Real.exp a * Real.exp (-(a/2)*(H.g.centreDist x Y/H.g.side)) := by
      rw [add_comm (unitStep i) x]
      refine (fine_shift_exp H.grid.lawful ha.le x Y i).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply Real.exp_le_exp.mpr
      have hd : 0 ≤ H.g.centreDist x Y / H.g.side :=
        div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      nlinarith only [mul_nonneg ha.le hd]
    refine h.trans ?_
    calc
      _ ≤ M/(H.g.side:ℝ)^(ds.length+1) *
          (Real.exp a * Real.exp (-(a/2)*(H.g.centreDist x Y/H.g.side))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = M*Real.exp a/(H.g.side:ℝ)^(ds.length+1) *
          Real.exp (-(a/2)*(H.g.centreDist x Y/H.g.side)) := by ring
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_right hM (le_add_of_nonneg_right (by positivity))

end SigmaModel.ObsEdgeMap
