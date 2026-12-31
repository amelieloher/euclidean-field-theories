module

public import SigmaModel.Proofs.Obs.Covariance.PredictionSymbol
public import SigmaModel.Proofs.Bg.Kernels.Strip.ContourShift
public import SigmaModel.Proofs.Tools.Kernels.BlockColumns
public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! Exponential row and column estimates for Prediction, L795–L798 and L861. -/

public section

open scoped Matrix

namespace SigmaModel.ObsPrediction

open FreeStep DriftSchur ObsEnergy

variable {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
  {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {D : Finset Lattice}

private theorem centreDist_translate (g : StepGrid) (x Y Z : Lattice) :
    g.centreDist (x + g.mat *ᵥ Z) (Y + Z) = g.centreDist x Y := by
  unfold StepGrid.centreDist StepGrid.centre
  simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add]
  congr 1
  all_goals ring

private theorem centreDist_block (hg : g.IsLawful) {x : Lattice} (hx : x ∈ g.block)
    (Y : Lattice) : g.centreDist x Y ≤ (g.side : ℝ) * (2 + 2 * latticeSize Y) := by
  have hx' := (ObsGrid.mem_block_iff_index hg x).mp hx
  have hcoord (i : Fin 2) : |g.coord x i| ≤ 1 / 2 := by
    have h := ObsGrid.index_error hg x i
    rw [hx'] at h
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h
    exact abs_le.mpr ⟨h.1, h.2.le⟩
  have h (i : Fin 2) : |(x i : ℝ) - g.centre Y i| ≤
      (g.side : ℝ) * (1 + latticeSize Y) := by
    have h0 := ObsGrid.physical_bound hg x (by norm_num) hcoord i
    have he : (x i : ℝ) - g.centre Y i =
        ((x i : ℝ) - g.centre 0 i) - (g.mat *ᵥ Y) i := by
      simp only [StepGrid.centre, Matrix.mulVec_zero, Pi.zero_apply, Int.cast_zero, add_zero]
      ring
    rw [he]
    have h1 : |((g.mat *ᵥ Y) i : ℝ)| ≤ (g.side : ℝ) * latticeSize Y := by
      refine (ObsTorus.coord_abs_le (g.mat *ᵥ Y) i).trans ?_
      rw [hg.euclNorm_mat]
      exact mul_le_mul_of_nonneg_left (euclNorm_le_latticeSize Y) (Nat.cast_nonneg _)
    exact (abs_sub _ _).trans (by nlinarith only [h0,h1, Nat.cast_nonneg (α := ℝ) g.side])
  have hN : 0 ≤ (g.side : ℝ) * (1 + latticeSize Y) := by
    have hn : 0 ≤ latticeSize Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  unfold StepGrid.centreDist
  rw [Real.sqrt_le_iff]
  constructor
  · exact (by linarith only [hN] : 0 ≤ (g.side : ℝ) * (2 + 2 * latticeSize Y))
  · have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
    rw [sq_abs] at h0 h1
    nlinarith only [h0,h1,sq_nonneg ((g.side : ℝ) * (1 + latticeSize Y))]

private theorem predDiff_translate (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hC : g.IsCovariance κ C) (ds : List (Fin 2)) (x Y Z : Lattice) :
    latticeDiff ds (fun x => g.pred C x (Y + Z)) (x + g.mat *ᵥ Z) =
      latticeDiff ds (fun x => g.pred C x Y) x := by
  have h (f f' : Lattice → ℝ) (ds : List (Fin 2)) (t : Lattice)
      (he : ∀ x, f (x + t) = f' x) (x : Lattice) :
      latticeDiff ds f (x + t) = latticeDiff ds f' x := by
    induction ds generalizing f f' x with
    | nil => exact he x
    | cons i ds ih =>
      simp only [latticeDiff]
      apply ih
      intro w
      rw [add_right_comm, he, he]
  exact h _ _ ds _ (fun x => prediction_translate hg.lawful
    (ObsFold.precision_abs hg hκ) hC Z x Y) x

private theorem plane_coarse (g : StepGrid) : Periods.plane.IsCoarse g Periods.plane := by
  intro x
  change x = 0 ↔ ∃ Y : Lattice, Y = 0 ∧ x = g.mat *ᵥ Y
  constructor
  · intro h
    exact ⟨0, rfl, by simp [h]⟩
  · rintro ⟨Y, rfl, h⟩
    simpa using h

private theorem block_card (hg : g.IsLawful) : g.block.card = g.side ^ 2 := by
  rw [(Bg.GridDigits.proof g.mat (grid_det_ne hg)).2 g.block (block_digits hg), grid_det hg]
  simp

/-- A uniform strip estimate gives exponential sums for every prediction row and column. -/
theorem prediction_kernel_bound (A : ℕ → ℝ) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ {F : FormClass} {g : StepGrid} {κ : Lattice → ℝ}
      {D : Finset Lattice}, AliasSetup A F g κ D →
      ∀ {C : Lattice → Lattice → ℝ}, g.IsCovariance κ C →
      ∀ ds : List (Fin 2), ds.length ≤ 3 →
        KernelLe (fun x Y => g.centreDist x Y / g.side) c
          (fun x Y => latticeDiff ds (fun x => g.pred C x Y) x)
          (B / (g.side : ℝ) ^ ds.length) (B * (g.side : ℝ) ^ (2 - (ds.length : ℤ))) := by
  obtain ⟨V,hV,hbound⟩ := predSymbol_bound A
  let b := coarseRate A / 2
  let c := b / 2
  have hb : 0 < b := half_pos (coarseRate_pos A)
  have hc : 0 < c := half_pos hb
  obtain ⟨W,hW,hdec⟩ := Bg.StripCoefficientDecay.proof (coarseRate A) b hb.le
    (by dsimp [b]; linarith only [coarseRate_pos A])
  let B := Real.exp (2 * c) * W * V
  refine ⟨c,B,hc,by dsimp [B]; positivity,?_⟩
  intro F g κ D H C hC ds hds
  let L := (g.side : ℝ)
  have hL : 0 < L := by dsimp [L]; exact_mod_cast H.grid.lawful.side_pos
  let K (x Y : Lattice) := latticeDiff ds (fun x => g.pred C x Y) x
  let J x Y := Real.exp (c * (g.centreDist x Y / L)) * ‖K x Y‖
  have hrow (x : Lattice) (hx : x ∈ g.block) :
      Summable (J x) ∧ ∑' Y, J x Y ≤ B / L ^ ds.length := by
    obtain ⟨f,hf,he⟩ := strip_of_box (by linarith [Real.pi_lt_d2] : Real.pi < 7 / 2)
      (predSymbol_differentiable H ds x) (hbound H ds hds x hx) (predSymbol_periodic_overlap H ds x)
    have hcf := predSymbol_coeff H hC ds x he
    have hd := (hdec (V / L ^ ds.length) (by positivity) f hf).2
    simp only [hcf, Complex.norm_real, ← Real.norm_eq_abs] at hd
    change Summable (fun Y => Real.exp (b * latticeSize Y) * ‖K x Y‖) ∧
      ∑' Y, Real.exp (b * latticeSize Y) * ‖K x Y‖ ≤ W * (V / L ^ ds.length) at hd
    have hle (Y : Lattice) : J x Y ≤ Real.exp (2 * c) *
        (Real.exp (b * latticeSize Y) * ‖K x Y‖) := by
      unfold J
      rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have ht : g.centreDist x Y / L ≤ 2 + 2 * latticeSize Y :=
        (div_le_iff₀ hL).mpr (by
          rw [mul_comm]
          exact centreDist_block H.grid.lawful hx Y)
      have hh := mul_le_mul_of_nonneg_left ht hc.le
      dsimp [c] at hh ⊢
      linarith only [hh]
    have hs := (hd.1.mul_left (Real.exp (2 * c))).of_nonneg_of_le
      (fun _ => by dsimp [J]; positivity) hle
    refine ⟨hs, (hs.tsum_le_tsum hle (hd.1.mul_left _)).trans ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hd.2 (Real.exp_pos _).le).trans_eq
      (by dsimp [B]; ring)
  have hJ (x Y Z : Lattice) : J (x + g.mat *ᵥ Z) (Y + Z) = J x Y := by
    simp only [J, K, centreDist_translate,
      predDiff_translate H.grid H.form hC ds x Y Z]
  have hrows (x : Lattice) : Summable (J x) ∧ ∑' Y, J x Y ≤ B / L ^ ds.length := by
    let k := x - g.mat *ᵥ g.index x
    have hk : k ∈ g.block := offset_mem H.grid.lawful x
    have he : k + g.mat *ᵥ g.index x = x := sub_add_cancel _ _
    let e' := Equiv.addRight (g.index x)
    have ht (Y : Lattice) : J x (e' Y) = J k Y := by
      change J x (Y + g.index x) = J k Y
      exact (congrArg (fun z => J z (Y + g.index x)) he.symm).trans (hJ k Y (g.index x))
    exact ⟨e'.summable_iff.mp (by simpa only [Function.comp_def, ht] using (hrow k hk).1),
      (e'.tsum_eq (J x)).symm.le.trans (by simpa only [ht] using (hrow k hk).2)⟩
  refine ⟨hrows, fun Y => ?_⟩
  obtain ⟨hs,hh⟩ := Tools.column_sum_le_of_block_covariant H.grid.lawful (plane_coarse g)
    J (fun _ _ => by dsimp [J]; positivity) hJ hrows Y
  refine ⟨hs, hh.trans_eq ?_⟩
  rw [block_card H.grid.lawful, Nat.cast_pow]
  have he : (L : ℝ) ^ (2 - (ds.length : ℤ)) = L ^ (2 : ℕ) / L ^ ds.length := by
    rw [zpow_sub₀ hL.ne', zpow_natCast]
    norm_num
  rw [he]
  ring

end SigmaModel.ObsPrediction
