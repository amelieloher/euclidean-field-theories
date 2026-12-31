module

public import SigmaModel.Proofs.Mob.RadialReduction.PeriodContext
public import SigmaModel.Proofs.Mob.RadialReduction.PreparedAssembly

/-! L5237–L5240. Insert the final graphical and scalar error budgets. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

theorem final_output_bounds {n L i j d : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {g : ℕ → StepGrid} (hg : g = fun _ => ordinaryGrid φ L)
    (b B : ℕ → ℝ) (β Pper bmin gap M p : ℝ) (_hp : 2 ≤ p) (N : ℕ) (_hij : i ≤ j)
    (hb : 1 ≤ B i) (hd : 1 ≤ d) (Cw Kw Cψ Ctuple : ℝ)
    (hCw : 0 ≤ Cw) (hKw : 0 ≤ Kw) (hCψ : 0 ≤ Cψ) (hCtuple : 0 ≤ Ctuple)
    (Z : ℝ) (Ψ : Amb n → Amb n)
    (W : (spinWindow 0 (spinRadius 1 (b j)) → Amb n) → Amb n)
    (hW : SpinCOne W)
    (hbound : ∀ q : Config (spinWindow 0 (spinRadius 1 (b j))) n,
      ‖W (ambientConfig q)‖ ≤ Cw ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, W (ambientConfig (rotConfig g q)) = g (W (ambientConfig q))) ∧
      ∀ v : spinWindow 0 (spinRadius 1 (b j)) × Fin n,
        ‖fderiv ℝ W (ambientConfig q) (FormCalc.frame q v)‖ ≤ Cw*((d:ℝ)*(2*B i)))
    (herror : ∀ (t : TuplePeriod) (_ht : t ∈ reductionPeriods L N j B bmin gap (B i) Pper)
      (hj : j ≤ t.k) (corner : Lattice), t.cells = spinDescendants (L^(t.k-j)) corner none →
      SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p.toNNReal
        (fun q => spinCellMean (L^(t.k-i)) corner none
          (fun x => Ψ (spinMeanVector 0 (L^i) Z t.X x none (q 0))) -
          spinCellMean (L^(t.k-j)) corner none (fun x => W fun y =>
            q ⟨j,by omega⟩ ((t.X.per j).proj (x+y.1))))
        (Cψ*(B i)^(-M-1)+Kw*(Ctuple*(B i)^(-M-3)))) :
    let C := 1+Cψ+2*d*Cw+Ctuple*Kw
    ∃ W : (spinWindow 0 (spinRadius 1 (b j)) → Amb n) → Amb n,
      SpinCOne W ∧ (∀ q : Config (spinWindow 0 (spinRadius 1 (b j))) n,
        ‖W (ambient q)‖ ≤ C ∧
        (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, W (ambient (rotConfig g q)) = g (W (ambient q))) ∧
        ∀ v : spinWindow 0 (spinRadius 1 (b j)) × Fin n,
          ‖fderiv ℝ W (ambient q) (FormCalc.frame q v)‖ ≤ C*(B i)^2) ∧
      ∀ (k : ℕ) (hjk : j ≤ k), bmin ≤ B k → gap*Real.log (B i) ≤ ((k-j:ℕ):ℝ) →
      ∀ (t w : ℕ) [NeZero t] [NeZero w],
        let T := towerSide L t k
        let W₀ := towerSide L w k
        MobRectWindow L N k (T 0) (W₀ 0) (B k) Pper →
        let X := rectChain T W₀
        let μ := X.locHistoryLaw (n := n) g b β k
        ∀ corner : Lattice,
          eLpNorm (fun q : X.LocHistory k n => spinCellMean (L^(k-i)) corner none
            (fun x => Ψ (spinMeanVector 0 (L^i) Z X x none (q 0))) -
              spinCellMean (L^(k-j)) corner none (fun x => W fun y =>
                q ⟨j,by omega⟩ ((X.per j).proj (x+y.1)))) (ENNReal.ofReal p) μ ≤
                  ENNReal.ofReal (C*(B i)^(-M-1)) := by
  intro C
  have hCpred : 2*(d:ℝ)*Cw ≤ C := by
    dsimp only [C]
    linarith only [hCψ,mul_nonneg hCtuple hKw]
  have hCwC : Cw ≤ C := by
    refine le_trans ?_ hCpred
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [hCw,hd',mul_nonneg (sub_nonneg.mpr hd') hCw]
  refine ⟨W,hW,fun q => ⟨(hbound q).1.trans hCwC,(hbound q).2.1,fun v => ?_⟩,?_⟩
  · refine ((hbound q).2.2 v).trans ?_
    calc
      _ = (2*(d:ℝ)*Cw)*(B i) := by ring
      _ ≤ C*(B i) := mul_le_mul_of_nonneg_right hCpred (zero_le_one.trans hb)
      _ ≤ C*(B i)^2 := mul_le_mul_of_nonneg_left (by nlinarith only [hb,sq_nonneg (B i-1)])
        (hCw.trans hCwC)
  · intro k hjk hBk hgapk t₀ w₀ _ _ T W₀ hwindow X μ corner
    let t : TuplePeriod := ⟨X,k,spinDescendants (L^(k-j)) corner none⟩
    have ht : t ∈ reductionPeriods L N j B bmin gap (B i) Pper :=
      ⟨hjk,hBk,hgapk,t₀,w₀,inferInstance,inferInstance,rfl,hwindow,corner,rfl⟩
    have hh := (herror t ht hjk corner rfl).2
    have hpq : ENNReal.ofReal p = (p.toNNReal:ℝ≥0∞) := rfl
    rw [hpq]
    dsimp only [μ]
    rw [hg]
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (B i)^(-M-3) ≤ (B i)^(-M-1) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith only [])
    calc
      _ ≤ Cψ*(B i)^(-M-1)+Kw*(Ctuple*(B i)^(-M-1)) := by gcongr
      _ = (Cψ+Ctuple*Kw)*(B i)^(-M-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        dsimp only [C]
        linarith only [mul_nonneg (by positivity : 0 ≤ 2*(d:ℝ)) hCw]) (by positivity)

end SigmaModel.MobRadialReduction
