module

public import SigmaModel.Proofs.Grad.ReferenceWeights.CovarianceBounds
public import SigmaModel.Proofs.Grad.ReferenceWeights.Finite
public import SigmaModel.Proofs.Grad.ReferenceWeights.FreeTrace
public import SigmaModel.Proofs.Grad.ReferenceWeights.MatrixTrace

/-! Closing the finite trace stability estimate, P2:L3238–3247. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact Grad SigmaModel.Pred ObsFold ObsTrace
open scoped Matrix

noncomputable section

structure FreeComparison (s : Schedule) (hs : s.Valid) (φ : ℝ → ℝ)
    (C C₀ : Fin s.J → Lattice → Lattice → ℝ) (b : ℤ → ℝ)
    (a U V : ℝ) : Prop where
  prediction : ∀ i : Fin s.J, let g := s.grid hs true i
    KernelLe (blockDistance g) a (fun x Y => g.liftP φ (C i) x Y-g.liftP φ (C₀ i) x Y)
      (V/b i.val) ((g.L : ℝ)^2*(V/b i.val))
  covariance : ∀ i : Fin s.J, KernelLe latticeDistance 0 (C i) U U
  difference : ∀ i : Fin s.J, KernelLe latticeDistance 0 (fun x y => C i x y-C₀ i x y)
    (V/b i.val) (V/b i.val)
  freeCovariance : ∀ i : Fin s.J, AbsBound (C₀ i)

theorem trace_stability {s : Schedule} {hs : s.Valid} {φ : ℝ → ℝ}
    {I : IncomingTower s hs true} {C C₀ : Fin s.J → Lattice → Lattice → ℝ}
    {b : ℤ → ℝ} {a D U V B₀ : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hB₀ : 1 ≤ B₀) (hsmall : D*(D/(s.L : ℝ)) ≤ 1/2)
    (hb : ∀ i : Fin s.J, 0 < b i.val)
    (hmono : ∀ i j : ℕ, j ≤ i → i ≤ s.J → b i ≤ B₀*b j)
    (hT : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP φ (C i)) a D (D/g.L))
    (hT₀ : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP φ (C₀ i)) a D (D/g.L))
    (hcmp : FreeComparison s hs φ C C₀ b a U V)
    (hf : ∀ i : Fin (s.J+1), planeFold (s.sideAt true i)
      (referencePlaneWeights s hs φ C i) = referenceWeights s hs φ I i)
    (hc : ∀ i : Fin s.J, planeFold (s.sideAt true i.val) (C i) =
      (s.grid hs true i).C φ (I i).K)
    (i : Fin s.J) :
    let : NeZero (s.sideAt true i.val) := s.levelNeZero hs true i.castSucc
    let c₀ := traceMean (planeFold (s.sideAt true i.val)
      (referencePlaneWeights s hs φ C₀ i.castSucc)) (planeFold (s.sideAt true i.val) (C₀ i))
    let M := 2*D^2+1
    |referenceTrace s hs φ I i - c₀| ≤
      (4*D*(Real.exp (2*a)*M)*V*B₀*U + M*V)/b i.val := by
  let : NeZero (s.sideAt true i.val) := s.levelNeZero hs true i.castSucc
  let R := s.sideAt true i.val
  let W := referencePlaneWeights s hs φ C i.castSucc
  let W₀ := referencePlaneWeights s hs φ C₀ i.castSucc
  let M := 2*D^2+1
  let ε := V*B₀/b i.val
  let H := 4*D*(Real.exp (2*a)*M)*ε
  have he : 0 ≤ ε := div_nonneg (mul_nonneg hV (by linarith)) (hb i).le
  have hS := weights_state ha hD hsmall hT i.castSucc
  have hS₀ := weights_state ha hD hsmall hT₀ i.castSucc
  have hdiff := weights_difference ha hD he hsmall hT hT₀ i.castSucc (fun j hj => by
    change j.val < i.val at hj
    have hbij : V / b j.val ≤ ε := by
      dsimp [ε]
      rw [div_le_div_iff₀ (hb j) (hb i)]
      have h := mul_le_mul_of_nonneg_left (hmono i.val j.val (by omega) i.isLt.le) hV
      linarith only [h, mul_assoc V B₀ (b j.val)]
    exact ObsEnergy.kernel_mono (hcmp.prediction j) hbij (by gcongr))
  have hw : planeFold R W = referenceWeights s hs φ I i.castSucc := hf i.castSucc
  have cBound (x y : Site R R) : |planeFold R (C i) x y| ≤ U :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (planeFold R (C i) x j))
      (Finset.mem_univ y)).trans (fold_absolute_row le_rfl (hcmp.covariance i) x)
  have hfold (K K₀ : Lattice → Lattice → ℝ) (hK : AbsBound K) (hK₀ : AbsBound K₀) :
      (planeFold R K - planeFold R K₀ : Matrix (Site R R) (Site R R) ℝ) =
        planeFold R (fun x y => K x y-K₀ x y) :=
    (ObsFold.fold_sub (Periods.square R R) (Periods.square R R) hK hK₀).symm
  have hCabs := AbsBound.of_weighted le_rfl latticeDistance_nonneg (hcmp.covariance i)
  have hwabs := AbsBound.of_weighted ha latticeDistance_nonneg hS.bound
  have hw₀abs := AbsBound.of_weighted ha latticeDistance_nonneg hS₀.bound
  have htrace := trace_mean_difference (W := planeFold R W) (W₀ := planeFold R W₀)
    (C := planeFold R (C i)) (C₀ := planeFold R (C₀ i)) (u := H) (u₀ := M)
    hU (div_nonneg hV (hb i).le)
    (fun x => by rw [hfold W W₀ hwabs hw₀abs]; exact fold_absolute_row ha hdiff x)
    (fun x => fold_absolute_row ha hS₀.bound x) cBound
    (fun x y => by
      rw [hfold (C i) (C₀ i) hCabs (hcmp.freeCovariance i)]
      exact (Finset.single_le_sum (fun j _ => abs_nonneg (planeFold R _ x j))
        (Finset.mem_univ y)).trans (fold_absolute_row le_rfl (hcmp.difference i) x))
  rw [hw, hc i] at htrace
  change |referenceTrace s hs φ I i - _| ≤ _ at htrace
  refine htrace.trans_eq ?_
  dsimp [H, ε, M]
  ring

end
end SigmaModel.GradReferenceWeights
