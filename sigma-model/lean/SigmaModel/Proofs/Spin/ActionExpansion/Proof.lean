module

public import SigmaModel.Statements.Spin.Expansion
import SigmaModel.Proofs.Spin.ActionExpansion.ChartBound
import SigmaModel.Proofs.Spin.ActionExpansion.FinalTransfer
import SigmaModel.Proofs.Spin.ActionExpansion.Precision
import SigmaModel.Proofs.Spin.Smoothing.Kernel
import SigmaModel.Proofs.Spin.Auxiliary.PotentialScales
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# SpinActionExpansion, L3472–L3477

The kinetic and observation quartics, area quadratic, and compensated
order-one terms have bounded ordered coefficients. The graph-chart
remainders and the smooth bulk terms satisfy the first derivative bound.
-/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel

open SpinActionExpansion

noncomputable section

private theorem finite_mass {κ : Lattice → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : HasSum (spinActionKernel σ κ) 0) :
    ∑ r ∈ spinActionSites σ, spinActionKernel σ κ r = 0 := by
  have he : (∑' r, spinActionKernel σ κ r) = ∑ r ∈ spinActionSites σ,
      spinActionKernel σ κ r := by
    apply tsum_eq_sum
    intro r hr
    by_cases hzero : r = 0
    · subst r
      exact (hr (Finset.mem_filter.mpr ⟨spinWindow_centre _ _, by
        simpa [euclNorm] using pow_nonneg hσ 5⟩)).elim
    · simp [spinActionKernel, hzero, hr]
  exact he.symm.trans h.tsum_eq

private theorem auxiliary_coarse (φ : ℝ → ℝ) (L r : ℕ) [NeZero L] :
    ((spinAux L r).per 0).IsCoarse (ordinaryGrid φ L) ((spinAux L r).per 1) := by
  let w := spinAuxSide L r
  change (Periods.square (towerSide L w 1 0) (towerSide L w 1 0)).IsCoarse
    (ordinaryGrid φ L) (Periods.square (towerSide L w 1 1) (towerSide L w 1 1))
  have e₀ : towerSide L w 1 0 = L * w := by simp [towerSide]
  have e₁ : towerSide L w 1 1 = w := by simp [towerSide]
  rw [e₀,e₁]
  exact ObsFold.square_coarse φ L w

private theorem regular_expansion (n : ℕ) (hn : 0 < n) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) (c C : ℝ) (hc : 0 < c)
    (L : ℕ) [NeZero L] (rates : ℕ → ℕ → ℝ) (Bcoef A₀ : ℝ) (d : ℕ)
    (hBC : 0 < Bcoef) (hA₀ : 0 < A₀) (hgrid : (ordinaryGrid φ L).IsRegular A)
    (hrate₁ : 0 < rates 1 1) (hrate₂ : 0 < rates 1 2) :
    ∃ (η B b₀ : ℝ) (h : ℕ), 0 < η ∧ 0 < B ∧ 1 < b₀ ∧
    ∀ (b : ℝ), b₀ ≤ b → let r := spinRadius 1 b
    ∀ (D : SpinAuxiliary L r n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b rates Bcoef A₀ d D O →
      let X := spinAux L r
      let I := (X.Grp 0 × Fin n) ⊕ (X.Grp 1 × Fin n)
      let dist := fun i j : I =>
        (X.per 0).dist (jointSite (ordinaryGrid φ L) (X.per 0) (X.per 1) i)
          (jointSite (ordinaryGrid φ L) (X.per 0) (X.per 1) j)
      ∀ e : Sph n, ∃ (A₂ : (Fin 2 → I) → ℝ) (A₄ : (Fin 4 → I) → ℝ),
        (∀ i, spinWickIncident dist η i A₂ + spinWickIncident dist η i A₄ ≤ B) ∧
        let err := fun q : ((X.Grp 0 × Fin n) → ℝ) × ((X.Grp 1 × Fin n) → ℝ) =>
          let z := Sum.elim q.1 q.2
          D.reducedPotential (ordinaryGrid φ L) e q -
            spinNoise b ^ 2 * (spinWickEval A₂ z + spinWickEval A₄ z)
        ∀ z w, ‖z‖ ≤ D.σ ^ 18 → ‖w‖ ≤ D.σ ^ 12 →
          ‖err (z,w)‖ + ‖fderiv ℝ err (z,w)‖ ≤ B * spinNoise b ^ 4 * D.σ ^ h := by
  classical
  let grid := ordinaryGrid φ L
  let η := min 1 (min (F.rate / 4) (min (rates 1 1 / 8) (rates 1 2 / 8)))
  have hF := F.rate_pos
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηF : 4*η ≤ F.rate := by
    have h : η ≤ F.rate / 4 :=
      (min_le_right (1:ℝ) _).trans (min_le_left (F.rate / 4) _)
    linarith
  have hηr₁ : 8*η ≤ rates 1 1 := by
    have h : η ≤ rates 1 1 / 8 :=
      (min_le_right (1:ℝ) _).trans ((min_le_right (F.rate / 4) _).trans
        (min_le_left (rates 1 1 / 8) (rates 1 2 / 8)))
    linarith
  have hηr₂ : 8*η ≤ rates 1 2 := by
    have h : η ≤ rates 1 2 / 8 :=
      (min_le_right (1:ℝ) _).trans ((min_le_right (F.rate / 4) _).trans
        (min_le_right (rates 1 1 / 8) (rates 1 2 / 8)))
    linarith
  obtain ⟨ct,Bt,hct,hBt,HK⟩ := SpinActionKernelSpec.proof F
  obtain ⟨δ,Berr,Bins,hδ,hBerr,hBins,H⟩ :=
    chartAction_bound n hgrid F rates Bcoef A₀ d hBC hA₀ η hη hη₁ hηF hηr₁ hηr₂ Bt hBt
  obtain ⟨b₀,hb₀,hthreshold⟩ := expansion_threshold n hδ hct
  obtain ⟨M,hM,hcard⟩ := SpinAuxPotential.site_card_bound 1 L le_rfl
  have hM' : 0 < M := zero_lt_one.trans_le hM
  let B := Bins + 4*M*Berr
  refine ⟨η,B,b₀,d+148,hη,by dsimp [B]; positivity,hb₀,?_⟩
  intro b hb r D O hD
  obtain ⟨hbD,_,hσ₁,hσ₂,K,i,κ,P,ε,ε',hKi,hcoef,hReal⟩ := hD
  obtain ⟨hO,hfold,f,hf,_,hjet,hact⟩ := hReal
  rw [hKi] at hO
  let X := spinAux L r
  let T := X.per 0
  let U := X.per 1
  have hTU : T.IsCoarse grid U := auxiliary_coarse φ L r
  obtain ⟨hσ,hg,hg₁,hsmall,hδ',htail,hcut⟩ := hthreshold b D.σ hb hσ₁ hσ₂
  have hbpos : 0 < b := zero_lt_one.trans (hb₀.trans_le hb)
  have hQ : D.ops.avg = foldKernel U.lift T.proj grid.avg := by
    rw [hfold]
    change foldKernel U.lift T.proj O.avg = _
    rw [hO.step.2.2.1]
  have hH : D.ops.gram T.step D.c₀ = fun x y =>
      foldKernel T.lift T.proj (convKer κ) x y + kerMul (kerT D.ops.avg) D.ops.avg x y := by
    rw [hfold]
    exact regular_folded_gram T U hc hO hTU
  obtain ⟨_,hmass,hsum,hK⟩ := HK κ hO.form D.σ hσ
  let I := (X.Grp 0 × Fin n) ⊕ (X.Grp 1 × Fin n)
  let dist := fun j k : I => T.dist (jointSite grid T U j) (jointSite grid T U k)
  intro X' I' dist' e
  obtain ⟨a₂,a₄,hinc,herr⟩ := H T U hTU e K i κ D.σ hO.form hcoef hσ
    (finite_mass (zero_le_one.trans hσ) hmass) f hf
  let Fchart := chartAction grid T U e K i κ D.σ (spinNoise b) f
  refine ⟨inputCoefficients a₂,inputCoefficients a₄,?_,?_⟩
  · intro o
    exact (add_le_add (incident_inputCoefficients_le a₂ dist η o)
      (incident_inputCoefficients_le a₄ dist η o)).trans
        ((hinc o).trans (show Bins ≤ B from le_add_of_nonneg_right (by positivity)))
  · intro err z w hz hw
    let R := D.σ ^ 18
    have hw' : ‖w‖ ≤ R := hw.trans (pow_le_pow_right₀ hσ (by decide : (12 : ℕ) ≤ 18))
    have htail' := folded_trunc_tail_bound hO.form T D.σ (zero_le_one.trans hσ)
      hsum (hK.trans (mul_le_mul_of_nonneg_left htail hBt.le))
    have hword (v : LocWord (spinActionPatch D.σ 0) n) (q : Config (spinActionPatch D.σ 0) n)
        (hv : v.IsUnit) (hlen : v.length ≤ 4) :
        spinNoise b ^ v.length * |Bg.rotWord v f (Bg.ambientConfig q)| ≤
          A₀ * spinNoise b ^ 6 * D.σ ^ d := by
      simpa only [hbD] using hjet v q hv (hlen.trans (by decide))
    let B₁ := ((Fintype.card (X.Grp 0) : ℝ) + Fintype.card (X.Grp 1)) *
      Berr * spinNoise b ^ 4 * D.σ ^ (d+128)
    have hnear := reduced_near D grid K i κ f hgrid hn (hbD.symm ▸ hbpos) hσ hQ hH hact
      e z w hz hw' (by simpa only [hbD] using hsmall) hcut
    simp only [hbD] at hnear
    have hE := joint_error_transfer R (spinNoise b ^ 2) B₁ Fchart (D.reducedPotential grid e)
      a₂ a₄ (herr (spinNoise b) hg hg₁ hsmall hδ' htail' hword) z w hz hw' hnear
    have hfinal := hE.2
    obtain ⟨hc₀,hc₁⟩ := hcard b D.σ (by linarith) hσ (by linarith)
    refine hfinal.trans ?_
    have hsum : (Fintype.card (X.Grp 0) : ℝ) + Fintype.card (X.Grp 1) ≤
        2*M*D.σ^20 := by linarith
    calc
      2*B₁ ≤ 2 * (2*M*D.σ^20) * Berr * spinNoise b^4 * D.σ^(d+128) := by
        dsimp [B₁]
        nlinarith only [mul_le_mul_of_nonneg_right hsum
          (show 0 ≤ 2 * Berr * spinNoise b ^ 4 * D.σ ^ (d+128) by positivity)]
      _ ≤ B * spinNoise b^4 * D.σ^(d+148) := by
        rw [pow_add D.σ d 148, show (148:ℕ)=20+128 by decide, pow_add D.σ 20 128,
          pow_add D.σ d 128]
        dsimp [B]
        nlinarith only [mul_nonneg (mul_nonneg hBins.le (pow_nonneg hg.le 4))
          (show 0 ≤ D.σ^d * (D.σ^20 * D.σ^128) by positivity)]

theorem SpinActionExpansion.proof : SpinActionExpansion.Stmt := by
  classical
  intro n hn φ hφ A F c C hc hC
  refine ⟨3,le_rfl,?_⟩
  intro L _ hL rates Bcoef A₀ d hBC hA₀
  by_cases h : (ordinaryGrid φ L).IsRegular A ∧ 0 < rates 1 1 ∧ 0 < rates 1 2
  · exact regular_expansion n (by omega) φ A F c C hc L rates Bcoef A₀ d hBC hA₀
      h.1 h.2.1 h.2.2
  · refine ⟨1,1,2,0,by norm_num,by norm_num,by norm_num,?_⟩
    intro b hb r D O hD
    obtain ⟨_,_,_,_,K,i,κ,P,ε,ε',hi,hpoly,hReal⟩ := hD
    have hg := hReal.1.grid
    rw [hi] at hg
    exact (h ⟨hg, (hpoly (1,1) (by simp [polyOrders])).1,
      (hpoly (1,2) (by simp [polyOrders])).1⟩).elim

end

end SigmaModel
