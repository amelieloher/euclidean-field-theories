module

public import SigmaModel.Proofs.Drift.MapContraction.FormalDecay
public import SigmaModel.Proofs.Drift.MapContraction.StepDistance
public import SigmaModel.Statements.Obs.Assembly
public import SigmaModel.Statements.Drift.MapMatching

/-!
# DriftMapContraction, L2418–L2422

The ordinary formal tower supplies geometric bounds for its scalar increments.
Its shift by one level is a second free tower over the same grid.
-/

public section

namespace SigmaModel.DriftMapContraction

private theorem smallOn_mono {g : StepGrid} {O : StepOps Lattice Lattice} {r X Y : ℝ}
    (h : O.SmallOn g Periods.plane Periods.plane r X) (hXY : X ≤ Y) :
    O.SmallOn g Periods.plane Periods.plane r Y := by
  have enlarge {A B : Type} {d : A → B → ℝ} {K : A → B → ℝ}
      (hK : KernelLe d r K X X) : KernelLe d r K Y Y :=
    ⟨fun x => ⟨(hK.1 x).1, (hK.1 x).2.trans hXY⟩,
      fun y => ⟨(hK.2 y).1, (hK.2 y).2.trans hXY⟩⟩
  exact ⟨enlarge h.cov, enlarge h.pred, enlarge h.avg, enlarge h.root, enlarge h.root',
    enlarge h.isoM, enlarge h.isoN⟩

private theorem make_formal_tower {A : ℕ → ℝ} {F : FormClass} {c₀ c B : ℝ}
    {root : (Lattice → ℝ) → EdgeCoef}
    {step : Bool → StepGrid → (Lattice → ℝ) → (Lattice → Lattice → ℝ) → StepOps Lattice Lattice}
    {g : StepGrid} {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    (hT : RegularTower A F c₀ c B root step (fun _ => g) κ C) (hg : g.IsReflective)
    {d R : ℝ} (hv : (⟨A, F.narrow, c₀, c, B, d, R⟩ : StepClass).IsValid) (n : ℕ) :
    let T : FormalTower :=
      ⟨n, c₀, Finset.univ, (fun _ => g), fun i => step (i = 0) g (κ i) (C i)⟩
    T.IsRegular ⟨A, F.narrow, c₀, c, B, d, R⟩ κ C (levelRoot c₀ root κ) := by
  intro T
  refine ⟨rfl, hT.start, hT.tower, by simp [levelRoot], fun i => ?_⟩
  have hi := hT.reflective (fun _ => hg)
  exact ⟨hv, hT.regular i,
    Or.inr ⟨rfl, hg, (hi i).1, (hi i).2.1, (hi (i + 1)).2.1, (hi i).2.2⟩⟩

theorem ordinary_scalar_decay
    (hGrid : GridInstances.Stmt) (hLap : LaplaceForm.Stmt) (hFree : FreeStep.Stmt)
    (hCov : Covariance.Stmt) (hIso : Isometry.Stmt) (hContract : FreeDifferenceContract.Stmt)
    (hInverse : InverseFormDifference.Stmt) (hCovDiff : CovarianceDifference.Stmt)
    (hBox : FormalBox.Stmt) (hTriangle : DriftTriangularDecay.Stmt)
    (hMap : DriftFormalMap.Stmt) (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
        ∃ (κ : ℕ → Lattice → ℝ) (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
          (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ) (C : ℝ),
          κ 0 = laplaceForm ∧ a 0 = 0 ∧ (∀ i, IsDriftJetLocal h (T i)) ∧
          IsDriftMapTrajectory φ L κ a T M α ζ ∧ 0 < C ∧
          ∀ i, |α (i + 1) - α i| + |ζ (i + 1) - ζ i| ≤ C * (3 / 4) ^ i := by
  obtain ⟨A, Lg, hg⟩ := hGrid φ hφ
  obtain ⟨F, c₀, c, B, Lf, root, step, hc₀, hc₀', hc, hB, htower, hdiff⟩ :=
    exists_regularTower hLap hFree hCov hIso hContract hInverse hCovDiff A
  let Cl : StepClass := ⟨A, F.narrow, c₀, c, B, c₀ / 32, (2 * √2) / c⟩
  have hCl : Cl.IsValid := ⟨by dsimp [Cl]; positivity, by dsimp [Cl]; linarith, hc₀', hc, hB,
    by dsimp [Cl]; rw [mul_div_cancel₀ _ hc.ne']⟩
  obtain ⟨Lb, hForm⟩ := formal_scalar_decay hBox hTriangle Cl (d + 1)
  obtain ⟨h₀, hh₀, hm⟩ := hMap d hd φ hφ Cl
  obtain ⟨La, ha⟩ := exists_nat_ge (16 * A 0)
  refine ⟨h₀, hh₀, fun h hh hle => ?_⟩
  obtain ⟨Lm, hm⟩ := hm h hh hle
  let L₀ := max Lg (max Lf (max Lb (max Lm (max La 1))))
  refine ⟨L₀, fun L _ hL hDy => ?_⟩
  have hAll : Lg ≤ L ∧ Lf ≤ L ∧ Lb ≤ L ∧ Lm ≤ L ∧ La ≤ L ∧ 1 ≤ L := by
    simpa only [L₀, max_le_iff] using hL
  obtain ⟨hLg, hLf, hLb, hLm, hLa, hL1⟩ := hAll
  let g := ordinaryGrid φ L
  have hgR : g.IsRegular A := (hg L hLg).1
  have hgS : g.IsReflective := (hg L hLg).2.1
  obtain ⟨κ, C₀, hT⟩ := htower (fun _ => g) fun _ => ⟨hgR, hLf⟩
  let ε := levelRoot c₀ root κ
  let T : FormalTower := ⟨d + 1, c₀, Finset.univ, (fun _ => g),
    fun i => step (i = 0) g (κ i) (C₀ i)⟩
  have hReg : T.IsRegular Cl κ C₀ ε := make_formal_tower hT hgS hCl (d + 1)
  have hShift : IsFreeTower (fun _ => g) (fun i => κ (i + 1)) (fun i => C₀ (i + 1)) :=
    ⟨fun i => hT.tower.cov (i + 1), fun i => hT.tower.next (i + 1)⟩
  obtain ⟨D, hD, hdiffL⟩ := hdiff L hLf
  have hA : A 0 ≤ (1 / 4 : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    have hNat : (La : ℝ) ≤ L := by exact_mod_cast hLa
    have hOne : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    nlinarith
  have hKDist := hdiffL (fun _ => g) (fun i => κ (i + 1)) κ (fun i => C₀ (i + 1)) C₀
    (1 / 4) (by norm_num) (by norm_num) hA (fun _ => ⟨hgR, rfl⟩)
    (fun i => ⟨hT.form (i + 1), hT.form i⟩) hShift hT.tower
  let r := min c (D⁻¹ / (2 * (L : ℝ)))
  let E := Real.exp (D⁻¹) * D
  have hr : 0 < r := lt_min hc (by positivity)
  have hE : 0 < E := mul_pos (Real.exp_pos _) hD
  have hOps (i : ℕ) : ((T.ops (i + 2)).sub (T.ops (i + 1))).SmallOn
      (T.grid (i + 1)) Periods.plane Periods.plane r (E * (1 / 4) ^ i) := by
    have hC := (hKDist (i + 1)).2.2
    have hC' : (T.ops (i + 2)).DistLe (T.ops (i + 1)) g D⁻¹
        (D * (1 / 4) ^ (i + 1)) := by simpa [T] using hC
    have hRoot (j : ℕ) : (ε (j + 2)).DistLe (ε (j + 1)) c (D * (1 / 4) ^ (j + 1)) := by
      simpa [ε, levelRoot] using (hKDist (j + 1)).2.1
    have hPow (j : ℕ) : D * (1 / 4 : ℝ) ^ (j + 1) ≤ D * (1 / 4 : ℝ) ^ j := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    have hε' : (ε (i + 3)).DistLe (ε (i + 2)) c (D * (1 / 4) ^ (i + 1)) :=
      fun S => (hRoot (i + 1) S).trans (hPow (i + 1))
    have hh := step_distance hL1 (inv_pos.mpr hD) hc (by positivity)
      (hReg.adapted (i + 2)).regular.step (hReg.adapted (i + 1)).regular.step hC'
      (hRoot i) hε'
    exact smallOn_mono hh (show Real.exp D⁻¹ * (D * (1 / 4) ^ (i + 1)) ≤ E * (1 / 4) ^ i by
      rw [← mul_assoc, show Real.exp D⁻¹ * D = E from rfl, pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by norm_num))
  obtain ⟨σ, bounds, C, hC, hσ, hFormal⟩ := hForm L hLb r E hr hE
  obtain ⟨hPoly, hDecay⟩ := hFormal T κ C₀ ε rfl hReg (fun _ => rfl) (fun _ => rfl) hOps
  obtain ⟨J, M, hJ, _, hTraj⟩ := hm L hLm hDy T κ C₀ ε (fun j m => σ (j, m))
    (∑ p ∈ polyOrders, |bounds p|) rfl rfl rfl hReg
    (fun i => (hPoly i).coefBound hσ)
  exact ⟨κ, T.poly, J, M, T.α, T.ζ, C, hReg.base, T.poly_zero, hJ, hTraj, hC, hDecay⟩

end SigmaModel.DriftMapContraction
