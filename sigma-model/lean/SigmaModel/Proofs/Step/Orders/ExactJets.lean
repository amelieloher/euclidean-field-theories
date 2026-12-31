module

public import SigmaModel.Proofs.Step.Exact.Adapted
public import SigmaModel.Proofs.Step.PolynomialSums.Spins
public import SigmaModel.Proofs.Step.FormalContraction.Adapted
public import SigmaModel.Proofs.Spin.Planar.Step
public import SigmaModel.Proofs.Tools.Kernels.Folding

/-! First-order prediction and the exact kernel identities on all periods (L1949–L1953). -/

public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction ObsFold ObsEnergy ObsTorus
open scoped Matrix

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X']

private theorem parent_project {g : StepGrid} {T : Periods X} {T' : Periods X'}
    (hg : g.IsLawful) (hT : T.IsCoarse g T') (x : Lattice) :
    T.blockOf g T' (T.proj x) = T'.proj (g.index x) := by
  have hp : T.proj (T.lift (T.proj x) - x) = 0 := by
    rw [map_sub, T.proj_lift, sub_self]
  obtain ⟨Y, hY, he⟩ := (hT _).mp hp
  change T'.proj (g.index (T.lift (T.proj x))) = _
  rw [show T.lift (T.proj x) = x + g.mat *ᵥ Y by rw [← he]; abel,
    hg.index_add, map_add, hY, add_zero]

private theorem parent_site (I : FormalInput X X') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) (p : X' × I.grid.block) :
    I.parent (blockSiteEquiv hg hT p) = p.1 := by
  obtain ⟨Y,k⟩ := p
  rw [blockSiteEquiv_apply]
  unfold FormalInput.parent Periods.siteOf
  rw [parent_project hg hT, add_comm, hg.index_add,
    (ObsFold.mem_block hg _).mp k.property, zero_add, I.coarse.proj_lift]

private theorem parent_abs_all (I : FormalInput X X') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse) : AbsBound (parentKernel I) := by
  refine ⟨1, I.grid.block.card, by norm_num, by positivity, ?_, ?_⟩
  · intro x
    have hz (Y : X') (hY : Y ≠ I.parent x) : ‖parentKernel I x Y‖ = 0 := by
      simp [parentKernel, Ne.symm hY]
    simp only [zero_mul, Real.exp_zero, one_mul]
    refine ⟨summable_of_ne_finset_zero (s := {I.parent x}) (by simpa using hz), ?_⟩
    rw [tsum_eq_single (I.parent x) hz]
    simp [parentKernel]
  · intro Y
    let e := blockSiteEquiv hg hT
    let S := Finset.univ.image (fun k : I.grid.block => e (Y, k))
    have hz (x : X) (hx : x ∉ S) : ‖parentKernel I x Y‖ = 0 := by
      have hn : I.parent x ≠ Y := by
        intro he
        apply hx
        obtain ⟨⟨Z,k⟩, rfl⟩ := e.surjective x
        have hZ : Z = Y := (parent_site I hg hT (Z,k)).symm.trans he
        subst Z
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      simp [parentKernel, hn]
    simp only [zero_mul, Real.exp_zero, one_mul]
    refine ⟨summable_of_ne_finset_zero hz, ?_⟩
    rw [tsum_eq_sum hz]
    refine (Finset.sum_le_card_nsmul S _ 1 (fun x _ => ?_)).trans ?_
    · by_cases h : I.parent x = Y <;> simp [parentKernel, h]
    · simpa [S] using (Nat.cast_le.mpr Finset.card_image_le :
        (S.card : ℝ) ≤ Fintype.card I.grid.block)

private theorem avg_support (I : FormalInput X X') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse)
    (hQ : I.ops.avg = foldKernel I.coarse.lift I.fine.proj I.grid.avg)
    (Y : X') (x : X) (hx : I.parent x ≠ Y) : I.ops.avg Y x = 0 := by
  obtain ⟨⟨Z,k⟩, rfl⟩ := (blockSiteEquiv hg hT).surjective x
  rw [parent_site I hg hT] at hx
  rw [hQ, avg_at_site hg hT, ite_eq_right hx]

private theorem avg_parent_all (I : FormalInput X X') (hg : I.grid.IsLawful)
    (hT : I.fine.IsCoarse I.grid I.coarse)
    (hQ : I.ops.avg = foldKernel I.coarse.lift I.fine.proj I.grid.avg)
    (hmass : I.AvgOne) : kerMul I.ops.avg (parentKernel I) = kerOne := by
  funext Y Z
  have h (x : X) : I.ops.avg Y x * parentKernel I x Z =
      (if Y = Z then I.ops.avg Y x else 0) := by
    unfold parentKernel
    by_cases hx : I.parent x = Y
    · simp [hx]
    · simp [avg_support I hg hT hQ Y x hx]
  unfold kerMul
  simp only [h]
  by_cases hYZ : Y = Z
  · subst Z
    simpa [kerOne] using (hmass Y).tsum_eq
  · simp [hYZ, kerOne]

private theorem full_gram_all (I : FormalInput X X') (hrows : AbsBound I.rows)
    (hQ : AbsBound I.ops.avg) : kerMul (kerT I.full) I.full = I.prec := by
  funext x z
  have hr := (hrows.transpose.mul hrows).1 x z |>.of_norm
  have hq := (hQ.transpose.mul hQ).1 x z |>.of_norm
  let F : RowOf X ⊕ X' → ℝ := fun h => I.full h x * I.full h z
  have h₁ : Summable (F ∘ Sum.inl) := hr
  have h₂ : Summable (F ∘ Sum.inr) := by
    change Summable (fun Y => -I.ops.avg Y x * -I.ops.avg Y z)
    simpa [kerT] using hq
  change ∑' h, F h = _
  rw [h₁.tsum_sum h₂]
  unfold FormalInput.prec StepOps.gram
  congr 1
  simp [kerMul, F, FormalInput.full, kerT]

/-- Exact identities and coefficient bounds needed in the order calculation. -/
structure OrderExactData (I : FormalInput X X') : Prop where
  rows : AbsBound I.rows
  avg : AbsBound I.ops.avg
  spin : PolynomialSums.UniformVec I.fineSpin
  crossEq : ∀ r, I.crossTerm r = formalDot (kerVec I.rows' outSpin r)
    (kerVec I.rows' (fun Y => I.blockMean Y - I.blockDir Y) r)
  defectEq : ∀ r, I.defectTerm r = 0
  normalEq : ∀ h, I.normalTerm h = 0

/-- Exact first jets and kernel facts used for all low-order cancellations. -/
structure ExactJets (I : FormalInput X X') : Prop where
  small : ∃ B, I.ops.SmallOn I.grid I.fine I.coarse 0 B
  exactData : OrderExactData I
  mass : I.AvgOne
  avgSupported : ∀ Y x, I.parent x ≠ Y → I.ops.avg Y x = 0
  offset0 : ∀ h a, PowerSeries.coeff 0 (I.offset h a) = 0
  offset1 : ∀ h a, PowerSeries.coeff 1 (I.offset h a) =
    MvPowerSeries.C (outerCoeff
      (kerMul I.full (fun x Y => parentKernel I x Y - I.ops.pred x Y)) h a)
  mean0 : ∀ x a, PowerSeries.coeff 0 (I.mean x a) = 0
  mean1 : ∀ x a, PowerSeries.coeff 1 (I.mean x a) =
    MvPowerSeries.C (outerCoeff
      (fun x Y => I.ops.pred x Y - parentKernel I x Y) x a)
  residual1 : ∀ h a, PowerSeries.coeff 1 (I.residual h a) = 0

theorem ExactJets.spin0 {I : FormalInput X X'} (h : ExactJets I) :
    ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0 :=
  (fineSpin_jet I h.mean0 h.mean1).1

theorem ExactJets.spin1 {I : FormalInput X X'} (h : ExactJets I) :
    ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a :=
  (fineSpin_jet I h.mean0 h.mean1).2

theorem adapted_jets (hExact : FormalExact.Stmt) {𝒞 : StepClass} {g : StepGrid}
    {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (hO : O.IsAdapted 𝒞 g sym κ C ε ε')
    (n : ℕ) (a : PolyCoef) (T : Periods X) (T' : Periods X')
    (hT : T.IsCoarse g T') : ExactJets (formalInput n 𝒞.c₀ sym g O a T T') := by
  let I := formalInput n 𝒞.c₀ sym g O a T T'
  have hg := hO.regular.grid.lawful
  obtain ⟨hex, B, hSmall⟩ := ExactKernel.exact_folded_small hO T T' hT
  obtain ⟨hr, _, _, hfullT, hC⟩ :=
    PolynomialSums.input_kernel_bounds I le_rfl hSmall
  have hfull : AbsBound I.full := by
    have he : kerT (kerT I.full) = I.full := rfl
    rw [← he]
    exact hfullT.transpose
  have hQ : AbsBound I.ops.avg := AbsBound.of_weighted le_rfl
    (fun _ _ => dist_nonneg T _ _) hSmall.avg
  have hP : AbsBound I.ops.pred := AbsBound.of_weighted le_rfl
    (fun _ _ => dist_nonneg T _ _) hSmall.pred
  obtain ⟨hmass,hPhysical,hCross,hDefect,hNormal⟩ :=
    hExact 𝒞 g O sym κ C ε ε' hO n a X X' T T' hT
  have hData : OrderExactData I :=
    ⟨hr, hQ, PolynomialSums.uniform_fineSpin I le_rfl hSmall, hCross, hDefect, hNormal⟩
  have hAvg : I.ops.avg = foldKernel T'.lift T.proj g.avg := by
    change foldKernel T'.lift T.proj O.avg = _
    rw [hO.regular.step.2.2.1]
  have hPred : ∀ x, HasSum (I.ops.pred x) 1 := by
    intro x
    change HasSum (foldKernel T.lift T'.proj O.pred x) 1
    rw [hO.regular.step.2.1, ← SpinPlanar.pred_mass hO.regular.grid
      hO.regular.form hO.regular.cov (T.lift x)]
    exact Tools.fold_row_hasSum _ _ _ _ ((SpinPlanar.pred_abs hO.regular.grid
      hO.regular.cov).row _)
  have hParent := parent_abs_all I hg hT
  have hQK := kerMul_sub_right hQ hParent hP
  rw [avg_parent_all I hg hT hAvg hmass] at hQK
  have hF r := (hPhysical I.ref (.inl rfl) outSpin r 0).1
  have hCo Y := (hPhysical I.ref (.inl rfl) outSpin (0 : RowOf X) Y).2
  obtain ⟨hOff0,hOff1⟩ := offset_jet I hPred hmass hF hCo hQK
  have hInv : kerMul I.ops.cov (kerMul (kerT I.full) I.full) = kerOne := by
    rw [full_gram_all I hr hQ]
    exact hex.cov_left
  let K := fun x Y => parentKernel I x Y - I.ops.pred x Y
  have hK : AbsBound K := by
    simpa only [K, sub_eq_add_neg] using hParent.add (abs_neg hP)
  obtain ⟨hMean0,hMean1⟩ := mean_jet I K hfull hC hK hInv hOff0 hOff1
  have hMean1' (x : X) (a : Leg X X') : PowerSeries.coeff 1 (I.mean x a) =
      MvPowerSeries.C (outerCoeff
        (fun x Y => I.ops.pred x Y - parentKernel I x Y) x a) := by
    rw [hMean1]
    cases a <;> simp [outerCoeff, K, neg_sub]
  refine ⟨⟨B,hSmall⟩, hData, hmass, avg_support I hg hT hAvg, hOff0, hOff1,
    hMean0, hMean1', ?_⟩
  intro h a
  change PowerSeries.coeff 1 (kerVec I.full I.mean h a + I.offset h a) = 0
  rw [map_add, kerVec_outer _ _ _ 1 hMean1, hOff1]
  have he : kerMul I.full (fun x Y => -K x Y) h =
      fun Y => -kerMul I.full K h Y := by
    funext Y
    simp [kerMul, mul_neg, tsum_neg]
  change MvPowerSeries.C (outerCoeff (kerMul I.full (fun x Y => -K x Y)) h a) +
    MvPowerSeries.C (outerCoeff (kerMul I.full K) h a) = 0
  cases a with
  | pole => simp [outerCoeff]
  | noise x => simp [outerCoeff]
  | out Y =>
    simp only [outerCoeff]
    rw [congrFun he Y, map_neg, neg_add_cancel]

end SigmaModel.FormalOrders

