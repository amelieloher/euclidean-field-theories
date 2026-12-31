module

public import SigmaModel.Proofs.Step.FormalContraction.Jets
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Obs.Fold.BlockSupport
public import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
public import SigmaModel.Statements.Obs.Scalar

/-!
# Exact linearised prediction for the plane input
L1949–L1953. The affine offset is the full row operator on the difference
between the parent field and the predicted field. The inverse normal operator
gives the first-order conditional mean.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical ObsFold ObsTorus ObsEnergy
open scoped Matrix

theorem plane_coarse (g : StepGrid) : Periods.IsCoarse g Periods.plane Periods.plane := by
  intro x
  change x = 0 ↔ ∃ Y : Lattice, Y = 0 ∧ x = g.mat *ᵥ Y
  constructor
  · intro h
    exact ⟨0, rfl, by simp [h]⟩
  · rintro ⟨Y,rfl,h⟩
    simpa using h

theorem plane_dist_eq (x y : Lattice) :
    Periods.plane.dist x y = euclNorm (y - x) := by
  have hz : ∀ z : {z : Lattice // Periods.plane.proj z = y - x},
      euclNorm z = euclNorm (y - x) := fun z => congrArg euclNorm z.2
  have : Nonempty {z : Lattice // Periods.plane.proj z = y - x} := ⟨⟨y - x, rfl⟩⟩
  rw [Periods.dist, iInf_congr hz, ciInf_const]

theorem plane_dist_nonneg (x y : Lattice) : 0 ≤ Periods.plane.dist x y := by
  rw [plane_dist_eq]
  exact Real.sqrt_nonneg _

theorem abs_neg {A B : Type} {K : A → B → ℝ} (hK : AbsBound K) :
    AbsBound (fun a b => -K a b) := by
  obtain ⟨r,c,hr,hc,h⟩ := hK
  exact ⟨r,c,hr,hc,by simpa only [Bg.KernelBound,norm_neg] using h⟩

private theorem parent_fiber (g : StepGrid) (hg : g.IsLawful) (Y x : Lattice)
    (hx : g.index x = Y) : x ∈ g.block.image (fun z => z + g.mat *ᵥ Y) := by
  refine Finset.mem_image.mpr ⟨x - g.mat *ᵥ Y, ?_, by abel⟩
  apply (ObsGrid.mem_block_iff_index hg _).mpr
  have h := hg.index_add (x - g.mat *ᵥ Y) Y
  rw [sub_add_cancel, hx] at h
  exact add_right_cancel (h.symm.trans (zero_add Y).symm)

theorem parent_abs (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hg : I.grid.IsLawful) : AbsBound (parentKernel I) := by
  let K := parentKernel I
  have hK (x Y : Lattice) : K x Y = if I.grid.index x = Y then 1 else 0 := by
    simp [K, parentKernel, FormalInput.parent, hf, hc, Periods.blockOf, Periods.plane]
  refine ⟨1, I.grid.block.card, by norm_num, by positivity, ?_, ?_⟩
  · intro x
    have hz (Y : Lattice) (hY : Y ≠ I.grid.index x) : ‖K x Y‖ = 0 := by
      simp [hK, Ne.symm hY]
    simp only [zero_mul, Real.exp_zero, one_mul]
    refine ⟨summable_of_ne_finset_zero (s := {I.grid.index x}) (by simpa using hz), ?_⟩
    rw [tsum_eq_single (I.grid.index x) hz]
    simp [hK]
  · intro Y
    let S := I.grid.block.image (fun z => z + I.grid.mat *ᵥ Y)
    have hz (x : Lattice) (hx : x ∉ S) : ‖K x Y‖ = 0 := by
      have h : I.grid.index x ≠ Y := fun h => hx (parent_fiber I.grid hg Y x h)
      simp [hK, h]
    simp only [zero_mul, Real.exp_zero, one_mul]
    refine ⟨summable_of_ne_finset_zero hz, ?_⟩
    rw [tsum_eq_sum hz]
    refine (Finset.sum_le_card_nsmul S _ 1 (fun x _ => ?_)).trans ?_
    · by_cases h : I.grid.index x = Y <;> simp [hK, h]
    · simpa using (Nat.cast_le.mpr Finset.card_image_le :
        (S.card : ℝ) ≤ I.grid.block.card)

theorem avg_parent (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hg : I.grid.IsLawful) (hQ : I.ops.avg = I.grid.avg) (hmass : I.AvgOne) :
    kerMul I.ops.avg (parentKernel I) = kerOne := by
  funext Y Z
  have hK (x : Lattice) : parentKernel I x Z = if I.grid.index x = Z then 1 else 0 := by
    simp [parentKernel, FormalInput.parent, hf, hc, Periods.blockOf, Periods.plane]
  have h (x : Lattice) : I.ops.avg Y x * parentKernel I x Z =
      (if Y = Z then I.ops.avg Y x else 0) := by
    rw [hK]
    by_cases hx : I.grid.index x = Y
    · simp [hx]
    · have hz : I.ops.avg Y x = 0 := by
        rw [hQ]
        exact avg_eq_zero_of_index_ne hg hx
      simp [hz]
  unfold kerMul
  simp only [h]
  by_cases hYZ : Y = Z
  · subst Z
    simpa [kerOne] using (hmass Y).tsum_eq
  · simp [hYZ, kerOne]

theorem kerMul_sub_right {A B D : Type} {K : A → B → ℝ} {F H : B → D → ℝ}
    (hK : AbsBound K) (hF : AbsBound F) (hH : AbsBound H) :
    kerMul K (fun x y => F x y - H x y) =
      fun x y => kerMul K F x y - kerMul K H x y := by
  funext x y
  simp only [kerMul, mul_sub]
  exact ((hK.mul hF).1 x y).of_norm.tsum_sub ((hK.mul hH).1 x y).of_norm

theorem full_abs (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane)
    (hR : AbsBound I.ops.root) (hQ : AbsBound I.ops.avg) : AbsBound I.full := by
  apply abs_sum_rows
  · change AbsBound I.rows
    unfold FormalInput.rows
    rw [hf]
    exact row_abs I.c₀ hR
  · change AbsBound (fun Y x => -I.ops.avg Y x)
    exact abs_neg hQ

theorem full_gram (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane)
    (hR : AbsBound I.ops.root) (hQ : AbsBound I.ops.avg) :
    kerMul (kerT I.full) I.full = I.ops.gram unitStep I.c₀ := by
  have hrows : AbsBound I.rows := by
    unfold FormalInput.rows
    rw [hf]
    exact row_abs I.c₀ hR
  funext x z
  have hr := (hrows.transpose.mul hrows).1 x z |>.of_norm
  have hq := (hQ.transpose.mul hQ).1 x z |>.of_norm
  let F : RowOf Lattice ⊕ Lattice → ℝ := fun h => I.full h x * I.full h z
  have h₁ : Summable (F ∘ Sum.inl) := hr
  have h₂ : Summable (F ∘ Sum.inr) := by
    change Summable (fun Y => -I.ops.avg Y x * -I.ops.avg Y z)
    simpa [kerT] using hq
  change ∑' h, F h = _
  rw [h₁.tsum_sum h₂]
  unfold StepOps.gram
  congr 1
  · unfold kerMul
    apply tsum_congr
    intro h
    simp [F, FormalInput.full, FormalInput.rows, hf, kerT]
    rfl
  · unfold kerMul
    apply tsum_congr
    intro Y
    simp [F, FormalInput.full, kerT]

/-- The exact linearised prediction at an adapted plane input. -/
theorem adapted_spin_jet (hExact : FormalExact.Stmt) (𝒞 : StepClass) (g : StepGrid)
    (O : StepOps Lattice Lattice) (sym : Finset (Bool × Bool × Bool))
    (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef)
    (hO : O.IsAdapted 𝒞 g sym κ C ε ε') (n : ℕ) (a : PolyCoef)
    (hP : ∀ x, HasSum (O.pred x) 1) (c B : ℝ) (hc : 0 < c)
    (hSmall : O.SmallOn g Periods.plane Periods.plane c B) :
    let I := formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
    (∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0) ∧
      (∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a) := by
  let I := formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
  have hg := hO.regular.grid.lawful
  have hOps : I.ops = O := StepOps.fold_plane _
  have hQ : I.ops.avg = g.avg := hOps ▸ hO.regular.step.2.2.1
  have hP' : ∀ x, HasSum (I.ops.pred x) 1 := hOps ▸ hP
  have hr : AbsBound I.ops.root := by
    rw [hOps]
    exact AbsBound.of_weighted hc.le (fun _ _ => plane_dist_nonneg _ _) hSmall.root
  have hq : AbsBound I.ops.avg := by
    rw [hOps]
    exact AbsBound.of_weighted hc.le (fun _ _ => plane_dist_nonneg _ _) hSmall.avg
  have hp : AbsBound I.ops.pred := by
    rw [hOps]
    exact AbsBound.of_weighted hc.le (fun _ _ => plane_dist_nonneg _ _) hSmall.pred
  have hC : AbsBound I.ops.cov := by
    rw [hOps]
    exact AbsBound.of_weighted hc.le plane_dist_nonneg hSmall.cov
  have hInv : kerMul I.ops.cov (kerMul (kerT I.full) I.full) = kerOne := by
    rw [full_gram I rfl hr hq, hOps]
    exact hO.regular.exact.cov_left
  obtain ⟨hmass,hPhysical,_,_,_⟩ :=
    hExact 𝒞 g O sym κ C ε ε' hO n a Lattice Lattice Periods.plane Periods.plane (plane_coarse g)
  have hFine r := (hPhysical I.ref (.inl rfl) outSpin r 0).1
  have hCoarse Y := (hPhysical I.ref (.inl rfl) outSpin (0 : RowOf Lattice) Y).2
  have hParent := parent_abs I rfl rfl hg
  have hQK := kerMul_sub_right hq hParent hp
  rw [avg_parent I rfl rfl hg hQ hmass] at hQK
  have hOff := offset_jet I hP' hmass hFine hCoarse hQK
  have hK : AbsBound (fun x Y => parentKernel I x Y - I.ops.pred x Y) := by
    simpa only [sub_eq_add_neg] using hParent.add (abs_neg hp)
  have hMean := mean_jet I _ (full_abs I rfl hr hq) hC hK hInv hOff.1 hOff.2
  apply fineSpin_jet I hMean.1
  intro x b
  rw [hMean.2]
  cases b <;> simp [outerCoeff, neg_sub]

end SigmaModel.FormalContraction
