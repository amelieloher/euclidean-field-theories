module

public import SigmaModel.Proofs.Stiff.MapRegularity.Lift
public import SigmaModel.Proofs.Drift.MapRegularity.Proof
public import SigmaModel.Proofs.Drift.OneStep.TensorNorm
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-!
# CompactFiniteMapRegularity

Paper 1 L2341–2348, Paper 2 P2:L2985–2991: the finite correction Lipschitz estimate when the
higher tensors are arbitrary actual periodic derivatives. The finite tensors are lifted to the
plane with `shortestTensorLift`, the scalar plane kernel is kept, and `DriftMapRegularity` is
applied at the rate `min h (h₁/4)`.
-/

public section

open scoped ENNReal

namespace SigmaModel

namespace CompactFiniteMapRegularity

/-- The scalar neighbourhood at a rate is contained in the one at any smaller rate. -/
theorem isDriftScalar_mono_rate {F : FormClass} {a h ε : ℝ} {κ : Lattice → ℝ} (hah : a ≤ h)
    (hκ : IsDriftScalar F h ε κ) : IsDriftScalar F a ε κ := by
  have hsum (f : Lattice → ℝ)
      (hf : Summable (fun x => |f x| * Real.exp (h * ∑ i, |(x i : ℝ)|))) :
      Summable (fun x => |f x| * Real.exp (a * ∑ i, |(x i : ℝ)|)) :=
    hf.of_nonneg_of_le (fun _ => by positivity) fun x =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hah (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
        (abs_nonneg _)
  obtain ⟨h₁, h₂, h₃, κ₀, hF, h₄, h₅⟩ := hκ
  refine ⟨hsum κ h₁, h₂, h₃, κ₀, hF, hsum κ₀ h₄, le_trans ?_ h₅⟩
  unfold driftStripNorm
  exact iSup₂_le fun p hp => le_iSup₂_of_le p (fun i => (hp i).trans_le hah) le_rfl

/-- The plane input with the given scalar kernel and the shortest lifts of the higher tensors. -/
noncomputable def planeInput {d R : ℕ} (κ : Lattice → ℝ) (U : DriftTensors d (Site R R)) :
    DriftTensors d Lattice :=
  ⟨convKer κ, shortestTensorLift U.F, shortestTensorLift U.G⟩

/-- The plane input folds back to the finite input. -/
theorem fold_planeInput {d R : ℕ} [NeZero R] (hR : 3 ≤ R) {κ : Lattice → ℝ}
    {U : DriftTensors d (Site R R)} (hK : U.K = Pred.planeFold R (convKer κ)) :
    (planeInput κ U).fold (Periods.square R R) = U := by
  obtain ⟨K, Fq, G⟩ := U
  unfold DriftTensors.fold planeInput
  simp only [DriftTensors.mk.injEq]
  exact ⟨hK.symm, fold_shortestTensorLift hR Fq, fold_shortestTensorLift hR G⟩

/-- A multilinear, translation invariant finite tensor with a quotient norm bound at rate `h₁`
lifts to a plane input tensor with the same bound at any rate at most `h₁/4`. -/
theorem lift_input {d m R : ℕ} {a h₁ B : ℝ} (hh₁ : 0 ≤ h₁) (ha : a ≤ h₁/4)
    {T : DriftTensor d (Site R R) (m+1)}
    (hB : driftTensorNorm (Periods.square R R).dist h₁ T ≤ ENNReal.ofReal B)
    (hA : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (m+1) => Amb d) ℝ,
      ∀ w, T I w = A w)
    (ht : ∀ x I w, T (fun j => x + I j) w = T I w) :
    IsDriftTensor a (shortestTensorLift T) ∧
      driftTensorNorm (fun x y => euclNorm (y - x)) a (shortestTensorLift T) ≤
        ENNReal.ofReal B := by
  have hn : driftTensorNorm (fun x y => euclNorm (y - x)) a (shortestTensorLift T) ≤
      ENNReal.ofReal B :=
    (DriftMapOneStepBounds.tensorNorm_rate_mono (fun x y : Lattice => euclNorm (y - x))
      (fun _ _ => Real.sqrt_nonneg _) m.succ_pos ha _).trans
      ((shortestTensorLift_norm_le T hh₁).trans hB)
  exact ⟨⟨hn.trans_lt ENNReal.ofReal_lt_top, shortestTensorLift_multilinear T hA,
    shortestTensorLift_translate T ht⟩, hn⟩

end CompactFiniteMapRegularity

open CompactFiniteMapRegularity in
theorem CompactFiniteMapRegularity.proof : CompactFiniteMapRegularity.Stmt := by
  intro φ hφ F d hd
  obtain ⟨c, h₀, hc, hh₀, hhF, H⟩ := DriftMapRegularity.proof φ hφ F d hd
  refine ⟨c, h₀, hc, hh₀, hhF, fun h h₁ hh hhs hh₁ _ => ?_⟩
  let a := min h (h₁/4)
  have ha : 0 < a := lt_min hh (by positivity)
  have hah : a ≤ h := min_le_left _ _
  have ha₁ : a ≤ h₁/4 := min_le_right _ _
  obtain ⟨ε, hε, L₀, H⟩ := H a ha (hah.trans hhs)
  refine ⟨ε, hε, max L₀ 2, le_max_right _ _, fun L hL _ B hB => ?_⟩
  obtain ⟨C, hC, H⟩ := H L ((le_max_left _ _).trans hL) B hB
  refine ⟨C, hC, fun κ κ' hκ hκ' s _ hs => ?_⟩
  intro P P' Q A A' hK hK' hT m hm δ
  have hR : 3 ≤ L * s := hs.trans (Nat.le_mul_of_pos_left _ (NeZero.pos L))
  have hfold : (planeInput κ A).fold P = A := fold_planeInput hR hK
  have hfold' : (planeInput κ' A').fold P = A' := fold_planeInput hR hK'
  have hinput : ∀ n, n = 4 ∨ n = 6 →
      IsDriftTensor a ((planeInput κ A).entry n) ∧
      IsDriftTensor a ((planeInput κ' A').entry n) ∧
      driftTensorNorm (fun x y => euclNorm (y - x)) a ((planeInput κ A).entry n) ≤
        ENNReal.ofReal B ∧
      driftTensorNorm (fun x y => euclNorm (y - x)) a ((planeInput κ' A').entry n) ≤
        ENNReal.ofReal B := by
    intro n hn
    have h₄ (U) (hU : U ∈ ({A, A'} : Set (DriftTensors d (Site (L*s) (L*s))))) :=
      let q := hT U hU 4 (Or.inl rfl)
      lift_input (m := 3) hh₁.le ha₁ q.1 q.2.1 q.2.2
    have h₆ (U) (hU : U ∈ ({A, A'} : Set (DriftTensors d (Site (L*s) (L*s))))) :=
      let q := hT U hU 6 (Or.inr rfl)
      lift_input (m := 5) hh₁.le ha₁ q.1 q.2.1 q.2.2
    have hA : A ∈ ({A, A'} : Set (DriftTensors d (Site (L*s) (L*s)))) := Set.mem_insert _ _
    have hA' : A' ∈ ({A, A'} : Set (DriftTensors d (Site (L*s) (L*s)))) :=
      Set.mem_insert_of_mem _ rfl
    rcases hn with rfl | rfl
    · exact ⟨(h₄ A hA).1, (h₄ A' hA').1, (h₄ A hA).2, (h₄ A' hA').2⟩
    · exact ⟨(h₆ A hA).1, (h₆ A' hA').1, (h₆ A hA).2, (h₆ A' hA').2⟩
  have hfinite := (H κ κ' (planeInput κ A) (planeInput κ' A')
    (isDriftScalar_mono_rate hah hκ) (isDriftScalar_mono_rate hah hκ') rfl rfl hinput m hm).2
    P P' (ObsFold.square_coarse φ L s)
  rw [hfold, hfold'] at hfinite
  refine DriftMapRegularity.lineBound_mono le_rfl (Finset.sum_le_sum fun j hj => ?_) hfinite
  have hj₀ : 0 < j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  have hrate : a/2 ≤ min h h₁/2 :=
    div_le_div_of_nonneg_right (le_min hah (ha₁.trans (by linarith))) zero_le_two
  exact DriftMapOneStepBounds.tensorNorm_rate_mono P.dist (Tools.dist_nonneg P) hj₀ hrate _

end SigmaModel
