module

public import SigmaModel.Proofs.Lift.Gluing.PeriodGeometry
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport
public import SigmaModel.Proofs.Obs.TorusStep.Grid

/-! Exact comparison of compensated, finite-range predictions in LiftGluing (L4003, L4058). -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof

open ObsTorus Tools

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- A block-covariant folded kernel may be evaluated at an arbitrary representative of its row. -/
theorem fold_at_rep {g : StepGrid} (T : Periods G) (U : Periods H) (hc : T.IsCoarse g U)
    (K : Lattice → Lattice → ℝ) (hK : ∀ x Y a, K (x + g.mat *ᵥ a) (Y + a) = K x Y)
    (v : Lattice) (Y : H) :
    foldKernel T.lift U.proj K (T.proj v) Y = ∑' z : {z : Lattice // U.proj z = Y}, K v z := by
  have hp : T.proj (T.lift (T.proj v) - v) = 0 := by rw [map_sub, T.proj_lift, sub_self]
  obtain ⟨a, ha, he⟩ := (hc _).mp hp
  have he' : T.lift (T.proj v) = v + g.mat *ᵥ a := by rw [← he]; abel
  let E : {z : Lattice // U.proj z = Y} ≃ {z : Lattice // U.proj z = Y} :=
    { toFun := fun z => ⟨z.val + a, by simp [z.property, ha]⟩
      invFun := fun z => ⟨z.val - a, by simp [z.property, ha]⟩
      left_inv z := Subtype.ext (add_sub_cancel_right _ _)
      right_inv z := Subtype.ext (sub_add_cancel _ _) }
  unfold foldKernel
  rw [← E.tsum_eq]
  exact tsum_congr fun z => by rw [he']; exact hK v z.val a

theorem centre_norm_le (g : StepGrid) (hg : g.IsLawful) (v : Lattice) :
    euclNorm v ≤ g.centreDist v 0 + g.side := by
  have h := euclNorm_add_le (2 • v - g.blockPlace 0) (g.blockPlace 0)
  rw [sub_add_cancel, eucl_two, centre_distance] at h
  have h0 := (IndexSpread.proof g hg 0 0).2.1
  rw [hg.origin] at h0
  have hb := centre_distance g 0 0
  simp only [nsmul_zero, zero_sub, euclNorm_neg] at hb
  linarith

theorem coarseNorm_le_centres (g : StepGrid) (hg : g.IsLawful) (v Y Z : Lattice) :
    (g.side : ℝ) * euclNorm (Y - Z) ≤ g.centreDist v Y + g.centreDist v Z := by
  have h := euclNorm_add_le (g.blockPlace Y - 2 • v) (2 • v - g.blockPlace Z)
  rw [show g.blockPlace Y - 2 • v + (2 • v - g.blockPlace Z) =
    2 • (g.mat *ᵥ (Y - Z)) by rw [block_place_eq, block_place_eq, Matrix.mulVec_sub]; abel,
    eucl_two, norm_mat hg, ← neg_sub (2 • v) (g.blockPlace Y), euclNorm_neg,
    centre_distance, centre_distance] at h
  linarith

theorem truncated_zero {g : StepGrid} (hg : g.IsLawful) (C : Lattice → Lattice → ℝ)
    (s : ℝ) (hside : (g.side : ℝ) ≤ s ^ 6) (v Z : Lattice)
    (h : s ^ 6 < g.centreDist v Z) :
    liftTruncatedPred g C s v Z = 0 := by
  have hne : Z ≠ g.index v := by
    intro he
    rw [he] at h
    exact (not_lt_of_ge ((IndexSpread.proof g hg v v).2.1.trans hside)) h
  simp [liftTruncatedPred, not_le.mpr h, hne]

/-- For a short row about the source, the fold into the source column has only its central term. -/
theorem fold_source {g : StepGrid} (hg : g.IsLawful) (T : Periods G) (U : Periods H)
    (hc : T.IsCoarse g U) (C : Lattice → Lattice → ℝ) (s r : ℝ)
    (hT : T.Long r) (hside : (g.side : ℝ) ≤ s ^ 6) (v o : Lattice)
    (hv : g.centreDist v 0 + s ^ 6 < r)
    (hK : ∀ x Y a, liftTruncatedPred g C s (x + g.mat *ᵥ a) (Y + a) =
      liftTruncatedPred g C s x Y) :
    foldKernel T.lift U.proj (liftTruncatedPred g C s) (T.proj (g.mat *ᵥ o + v)) (U.proj o) =
      liftTruncatedPred g C s v 0 := by
  classical
  rw [fold_at_rep T U hc _ hK]
  let E : {z : Lattice // U.proj z = 0} ≃ {z : Lattice // U.proj z = U.proj o} :=
    { toFun := fun z => ⟨z.val + o, by simp [z.property]⟩
      invFun := fun z => ⟨z.val - o, by simp [z.property]⟩
      left_inv z := Subtype.ext (add_sub_cancel_right _ _)
      right_inv z := Subtype.ext (sub_add_cancel _ _) }
  rw [← E.tsum_eq]
  have he (z : {z : Lattice // U.proj z = 0}) :
      liftTruncatedPred g C s (g.mat *ᵥ o + v) (E z) = liftTruncatedPred g C s v z := by
    rw [add_comm]
    exact hK v z.val o
  simp only [he]
  rw [tsum_eq_single ⟨0, map_zero _⟩]
  intro z hz
  have hne : z.val ≠ 0 := fun he => hz (Subtype.ext he)
  apply truncated_zero hg C s hside
  by_contra! hh
  have hm : g.mat *ᵥ z.val ≠ 0 := by
    intro he
    have hi := hg.index_add 0 z.val
    rw [zero_add, he, hg.origin, zero_add] at hi
    exact hne hi.symm
  have hlong := hT (g.mat *ᵥ z.val) hm ((hc _).mpr ⟨z, z.property, rfl⟩)
  rw [norm_mat hg] at hlong
  have hdist := coarseNorm_le_centres g hg v z.val 0
  rw [sub_zero] at hdist
  linarith

theorem truncated_fold_zero (X : TorusChain) (g : StepGrid) (i : ℕ)
    (hg : g.IsLawful) (C : Lattice → Lattice → ℝ) (s : ℝ)
    (hside : (g.side : ℝ) ≤ s ^ 6) (x : X.Grp i) (Y : X.Grp (i + 1))
    (hfar : s ^ 6 < X.liftParentDist g i x Y) :
    foldKernel (X.per i).lift (X.per (i + 1)).proj (liftTruncatedPred g C s) x Y = 0 := by
  unfold foldKernel
  refine (tsum_congr fun z => ?_).trans tsum_zero
  apply truncated_zero hg C s hside
  exact hfar.trans_le (parentDist_le X g i x Y z.val z.property)

end SigmaModel.LiftGluingProof

