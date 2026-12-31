module

public import SigmaModel.Proofs.Stiff.JetStep.RefInput
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# The constants of the reference step

For `ReferenceJetStep` (P2:L2975–3023). The cited estimates at a fixed block side and fixed
history constants, gathered in one structure, and the elementary consequences.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Compact

/-- Rates, constants and cited estimates at one block side. -/
structure Setting (φ : ℝ → ℝ) (F : FormClass) (d L : ℕ) [NeZero L] where
  a : ℝ
  h : ℝ
  h₁ : ℝ
  B : ℝ
  Creg : ℝ
  cL : ℝ
  cP : ℝ
  cH : ℝ
  cS : ℝ
  cF : ℝ
  ε : ℝ
  CL : ℝ
  CP : ℝ
  tP : ℝ
  ts : ℝ
  AH : ℝ
  BH : ℝ
  AS : ℝ
  AF : ℝ
  ag : ℕ → ℝ
  hh : 0 < h
  hh₁ : 0 < h₁
  hB : 0 < B
  hCreg : 0 < Creg
  hcF : 0 ≤ cF
  hCL : 0 < CL
  hCP : 0 < CP
  hBH : 0 < BH
  hAH : 0 ≤ AH
  hAS : 0 < AS
  rateL : h ≤ cL / 4 ∧ h₁ ≤ cL / 4
  rateP : h ≤ cP / 4 ∧ h₁ ≤ cP / 4
  rateH : h ≤ cH / 4 ∧ h₁ ≤ cH / 4
  rateA : h ≤ a / 16 ∧ h₁ ≤ a / 16
  rateS : h ≤ cS / 4
  ts_pos : 0 < ts
  ts_P : ts ≤ tP
  ts_eighth : ts ≤ 1 / 8
  ts_Creg : Creg * ts ≤ ε
  ts_B : 2 * B * ts ≤ ε
  ts_coupling : (B + 1) * ts ≤ 1 / 8
  smallH : AH / L ≤ 1 / 16
  smallS : AS / (L : ℝ) ^ 2 ≤ 1 / 16
  regular : (ordinaryGrid φ L).IsRegular ag
  lip : ∀ (κ κ' : Lattice → ℝ), IsDriftScalar F h ε κ → IsDriftScalar F h ε κ' →
    ∀ s : ℕ, ∀ [NeZero s], 3 ≤ s →
    ∀ (A A' : DriftTensors d (Site (L * s) (L * s))),
      A.K = planeFold (L * s) (convKer κ) → A'.K = planeFold (L * s) (convKer κ') →
      (∀ U ∈ ({A, A'} : Set (DriftTensors d (Site (L * s) (L * s)))),
        ∀ m, m = 4 ∨ m = 6 →
        driftTensorNorm (Periods.square (L * s) (L * s)).dist (min h₁ (h / 4)) (U.entry m) ≤
          ENNReal.ofReal (refMass (max h h₁) B + 1) ∧
        (∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
          ∀ w, U.entry m I w = T w) ∧
        ∀ x I w, U.entry m (fun j => x + I j) w = U.entry m I w) →
      ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
        let δ := ∑ j ∈ ({2, 4, 6} : Finset ℕ),
          driftTensorNorm (Periods.square (L * s) (L * s)).dist (min h (min h₁ (h / 4)) / 2)
            (A.entry j - A'.entry j)
        DriftCorrectionLineBound (Periods.square s s).dist cL CL δ (fun u p =>
          let D := driftFiniteCorrections (stepAverage φ L s) (A.mix A' u) m
          if p = 0 then D.1 else D.2)
  high : ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
    IsDriftScalar F (min h₁ (h / 4)) ε κ → (ordinaryGrid φ L).IsCovariance κ C →
    ∀ (s : ℕ) [NeZero s] (T : DriftTensors d (Site (L * s) (L * s))) (m : ℕ),
      m = 4 ∨ m = 6 → HasDriftWardAt T (m - 1) →
      (∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
        ∀ w, T.entry m I w = A w) →
      (∀ I w (k : Equiv.Perm (Fin m)), T.entry m (I ∘ k) (w ∘ k) = T.entry m I w) →
      let N := fun j => driftTensorNorm (Periods.square (L * s) (L * s)).dist
        (min h₁ (h / 4)) (T.entry j)
      driftTensorNorm (Periods.square s s).dist cH
        (driftTensorPrediction (foldKernel (Periods.square (L * s) (L * s)).lift
          (Periods.square s s).proj ((ordinaryGrid φ L).pred C)) (T.entry m)) ≤
        ENNReal.ofReal (AH / (L : ℝ) ^ (m - 3)) * N m +
          ENNReal.ofReal BH * (N 2 + if m = 6 then N 4 else 0)
  period : ∀ (κ : ℕ → Lattice → ℝ) (polys : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
      (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
    (∀ i, IsForm F (κ i) ∧
      driftSeriesNorm (max h h₁) (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B ∧
      |α i| + |ζ i| ≤ B ∧ IsDriftJetLocal (max h h₁) (T i)) →
    IsDriftMapTrajectory φ L κ polys T M α ζ →
    ∀ i (s : ℕ) [NeZero s], 3 ≤ s → ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
    ∀ t : ℝ, 0 < t → t ≤ tP →
      1 / 2 ≤ driftCoupling (α i) (ζ i) t ∧
      driftTensorNorm (Periods.square s s).dist cP (fun I w =>
        driftSquareMap φ L s ((T i).eval t) t m I w - driftCoupling (α i) (ζ i) t *
          (((T (i + 1)).eval (t / driftCoupling (α i) (ζ i) t)).fold
            (Periods.square s s)).entry m I w) ≤
        ENNReal.ofReal (CP * (t ^ (4 - m / 2) + t * Real.exp (-cP * s)))
  schurAff : ∀ κ, IsDriftScalar F h ε κ →
    ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
      driftAffine ((ordinaryGrid φ L).nextForm C) = driftAffine κ ∧
      Summable (fun x => |(ordinaryGrid φ L).nextForm C x| * Real.exp (2 * cS * euclNorm x))
  schurLip : ∀ κ κ' C C', IsDriftScalar F h ε κ → IsDriftScalar F h ε κ' →
    (ordinaryGrid φ L).IsCovariance κ C → (ordinaryGrid φ L).IsCovariance κ' C' →
    driftStripNorm ((ordinaryGrid φ L).nextForm C - (ordinaryGrid φ L).nextForm C') cS ≤
      ENNReal.ofReal AS * driftStripNorm (κ - κ') h ∧
    (driftAffine κ = driftAffine κ' →
      driftStripNorm ((ordinaryGrid φ L).nextForm C - (ordinaryGrid φ L).nextForm C') cS ≤
        ENNReal.ofReal (AS / (L : ℝ) ^ 2) * driftStripNorm (κ - κ') h)
  fold : ∀ κ, IsDriftScalar F h ε κ →
    let g := ordinaryGrid φ L
    ∃ C, g.IsCovariance κ C ∧
      Summable (fun x => |g.nextForm C x| * Real.exp (2 * cF * euclNorm x)) ∧
      (∀ x, g.nextForm C (-x) = g.nextForm C x) ∧
      (∀ x y, |C x y| ≤ AF * (L : ℝ) ^ 2 * Real.exp (-cF * euclNorm (x - y) / L)) ∧
      (∀ x Y, |g.pred C x Y| +
        L * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
          AF * Real.exp (-cF * euclNorm (g.index x - Y))) ∧
      ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
        [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
        (P : Periods X) (P' : Periods Y), P.IsCoarse g P' →
        let Q := driftAverageMatrix g P P'
        let K := Matrix.of (foldKernel P.lift P.proj (convKer κ))
        let C' := (K + Qᵀ * Q)⁻¹
        C'.PosSemidef ∧
        foldKernel P.lift P.proj C = C' ∧
        (foldKernel P.lift P'.proj (g.pred C) : Matrix X Y ℝ) = C' * Qᵀ ∧
        (1 - Q * C' * Qᵀ : Matrix Y Y ℝ) =
          foldKernel P'.lift P'.proj (convKer (g.nextForm C))

namespace Setting

variable {φ : ℝ → ℝ} {F : FormClass} {d L : ℕ} [NeZero L] (E : Setting φ F d L)

/-- The localization rate of the finite inputs. -/
@[expose] def h' : ℝ := min E.h₁ (E.h / 4)

/-- The localization rate of the plane series. -/
@[expose] def H : ℝ := max E.h E.h₁

/-- The common output rate. -/
@[expose] def ρ : ℝ := min (E.cL / 2) (min E.a (min (E.cP / 2) (E.cH / 2)))

/-- The loss in passing from the scalar strip to finite matrix entries. -/
@[expose] def mK : ℝ := latticeMass (E.h / 2 - E.h')

theorem h'_pos : 0 < E.h' := lt_min E.hh₁ (by have := E.hh; positivity)

theorem h'_le_h : E.h' ≤ E.h :=
  (min_le_right _ _).trans (by have := E.hh; linarith)

theorem h'_le_h₁ : E.h' ≤ E.h₁ := min_le_left _ _

theorem H_pos : 0 < E.H := E.hh.trans_le (le_max_left _ _)

theorem h_le_H : E.h ≤ E.H := le_max_left _ _

theorem h'_le_H : E.h' ≤ E.H / 4 := by
  unfold h' H
  have h1 := min_le_left E.h₁ (E.h / 4)
  have h2 := min_le_right E.h₁ (E.h / 4)
  have h3 := le_max_left E.h E.h₁
  linarith

theorem h_lt_ρ : E.h < E.ρ ∧ E.h₁ < E.ρ := by
  have h1 := E.hh
  have h2 := E.hh₁
  have hL := E.rateL
  have hP := E.rateP
  have hHr := E.rateH
  have hA := E.rateA
  constructor <;>
    refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)) <;>
    linarith [hL.1, hL.2, hP.1, hP.2, hHr.1, hHr.2, hA.1, hA.2]

theorem ρ_pos : 0 < E.ρ := E.hh.trans E.h_lt_ρ.1

theorem ρ_le_cL : E.ρ ≤ E.cL / 2 := min_le_left _ _

theorem ρ_le_a : E.ρ ≤ E.a := (min_le_right _ _).trans (min_le_left _ _)

theorem ρ_le_cP : E.ρ ≤ E.cP / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem ρ_le_cH : E.ρ ≤ E.cH / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem mK_nonneg : 0 ≤ E.mK := latticeMass_nonneg _

theorem cL_nonneg : 0 ≤ E.cL := by have := E.rateL.1; have := E.hh; linarith

theorem cP_nonneg : 0 ≤ E.cP := by have := E.rateP.1; have := E.hh; linarith

theorem cH_nonneg : 0 ≤ E.cH := by have := E.rateH.1; have := E.hh; linarith

theorem cS_nonneg : 0 ≤ E.cS := by have := E.rateS; have := E.hh; linarith

/-- The finite matrix of a small difference of scalar kernels. -/
theorem matrix_of_strip {s : ℕ} [NeZero s] {f : Lattice → ℝ} {M : ℝ} (hf : StripLe E.h f M)
    (he : ∀ x, f (-x) = f x) : MatrixLe (planeFold s (convKer f)) E.h' (M * E.mK) := by
  refine matrixLe_planeFold E.h'_pos.le ?_ hf.nonneg (hf.entry E.hh he)
  have h1 : E.h' ≤ E.h / 4 := min_le_right _ _
  linarith [E.hh]

/-- The Schur identities for a kernel of the neighbourhood. -/
theorem schur {κ : Lattice → ℝ} (hκ : IsDriftScalar F E.h E.ε κ) {C : Lattice → Lattice → ℝ}
    (hC : (ordinaryGrid φ L).IsCovariance κ C) (s : ℕ) [NeZero s] : StepSchur φ L s κ C :=
  step_schur E.hh.le E.hcF E.regular E.fold hκ hC s

/-- A Schur kernel of the neighbourhood: its affine coefficient and strip summability. -/
theorem next_data {κ : Lattice → ℝ} (hκ : IsDriftScalar F E.h E.ε κ)
    {C : Lattice → Lattice → ℝ} (hC : (ordinaryGrid φ L).IsCovariance κ C) :
    driftAffine ((ordinaryGrid φ L).nextForm C) = driftAffine κ ∧
      Summable (fun x => |(ordinaryGrid φ L).nextForm C x| * Real.exp (E.h * stepNorm x)) := by
  obtain ⟨C₁, hC₁, haff, hs⟩ := E.schurAff κ hκ
  have hu : C = C₁ := DriftHighPrediction.covariance_unique E.regular
    (DriftMapFold.scalar_abs_summable E.hh.le hκ) hC hC₁
  subst hu
  refine ⟨haff, hs.of_nonneg_of_le (fun _ => by positivity) fun x => ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have h1 : (stepNorm x : ℝ) ≤ 2 * euclNorm x := DriftHighPrediction.stepNorm_le_two_eucl x
  have h2 : 0 ≤ euclNorm x := Real.sqrt_nonneg _
  have h3 := mul_le_mul_of_nonneg_left h1 E.hh.le
  have h4 := mul_le_mul_of_nonneg_right E.rateS h2
  have h5 := mul_nonneg E.cS_nonneg h2
  linarith

/-- The strip bound for the difference of two Schur kernels. -/
theorem next_strip {κ κ' : Lattice → ℝ} (hκ : IsDriftScalar F E.h E.ε κ)
    (hκ' : IsDriftScalar F E.h E.ε κ') {C C' : Lattice → Lattice → ℝ}
    (hC : (ordinaryGrid φ L).IsCovariance κ C) (hC' : (ordinaryGrid φ L).IsCovariance κ' C')
    {M : ℝ} (hM : StripLe E.h (κ - κ') M) :
    StripLe E.h ((ordinaryGrid φ L).nextForm C - (ordinaryGrid φ L).nextForm C') (E.AS * M) ∧
    (driftAffine κ = driftAffine κ' →
      StripLe E.h ((ordinaryGrid φ L).nextForm C - (ordinaryGrid φ L).nextForm C')
        (E.AS / (L : ℝ) ^ 2 * M)) := by
  have hs : Summable (fun x => |((ordinaryGrid φ L).nextForm C -
      (ordinaryGrid φ L).nextForm C') x| * Real.exp (E.h * stepNorm x)) := by
    refine ((E.next_data hκ hC).2.add (E.next_data hκ' hC').2).of_nonneg_of_le
      (fun _ => by positivity) fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
  have hle : E.h ≤ E.cS := by
    have := E.rateS
    have := E.hh
    linarith
  have hb (K : ℝ) (hK : 0 ≤ K) (hn : driftStripNorm ((ordinaryGrid φ L).nextForm C -
      (ordinaryGrid φ L).nextForm C') E.cS ≤ ENNReal.ofReal K * driftStripNorm (κ - κ') E.h) :
      StripLe E.h ((ordinaryGrid φ L).nextForm C - (ordinaryGrid φ L).nextForm C') (K * M) := by
    refine stripLe_of_norm hs (mul_nonneg hK hM.nonneg) ?_
    refine (driftStripNorm_mono hle _).trans (hn.trans ?_)
    rw [ENNReal.ofReal_mul hK]
    exact mul_le_mul' le_rfl hM.norm
  obtain ⟨h1, h2⟩ := E.schurLip κ κ' C C' hκ hκ' hC hC'
  exact ⟨hb E.AS E.hAS.le h1, fun h => hb _ (div_nonneg E.hAS.le (sq_nonneg _)) (h2 h)⟩

end Setting

end

end SigmaModel.ReferenceJetStep
