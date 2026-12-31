module

public import SigmaModel.Proofs.Spin.SameAncestor.FixedStep
public import SigmaModel.Proofs.Spin.SameAncestor.CompanionCovariance
public import SigmaModel.Proofs.Spin.SameAncestor.CloseStep

/-! L3727–L3738: finish the signed covariance estimate at the actual
level, with all constants independent of the signed array. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory ObsTrace SpinContraction SpinPredictionBounds SpinSource
open scoped ENNReal NNReal

@[expose] noncomputable def commonBudget (n : ℕ) (R V A' Btest Ca Ksize Cd : ℝ) : ℝ :=
  1 + |A'| + Btest + (1+2*R) + ((n : ℝ)-1)*V*(3+2*R)^2 +
    4*Cd*Btest^2*(1+Fintype.card (Fin 1 → Fin n)) + Ca*Ksize + Ca+Ksize+n

/-- The fixed signed estimate with a budget uniform over the tests and
the common ancestor. -/
theorem common_step {n i j : ℕ} {b B : ℕ → ℝ} {β M A' : ℝ}
    (T : TraceTower) [NeZero T.L] (X : TorusChain) (hn : 3 ≤ n)
    (hX : X.IsCompatible T.grid j) (hi : i < j)
    (hr : ∀ k < i+1, (T.grid k).IsRegular T.A ∧ 0 < b k)
    (Dpred : SpinPredictionData n 1 T.grid b 0) {d : ℕ}
    (hTest : SpinPredictionTests T.C B j A' d Dpred)
    (hMom : SpinPredictionMoments T.C B j β 2 M A' X Dpred)
    (c R Btest Ca Ksize Cd J : ℝ) (hc : 0 < c) (hR : 0 < R)
    (hBt : 0 < Btest) (hCa : 0 < Ca) (hKs : 0 < Ksize) (hCd : 0 < Cd)
    (hb : 1 < b i)
    (hRad : T.L ≤ spinRadius 1 (b i))
    (hLong : (X.per (0+i)).Long (2*(spinRadius 1 (b i) : ℝ)))
    (o : Lattice) (u : Lattice →₀ ℝ) (hu : u.sum (fun _ a => |a|) ≤ 1)
    (hAnc : ∀ x ∈ u.support, ancestor T.grid 0 x i = o)
    (hp : ∀ x ∈ u.support, StarLe c o (T.row 0 i x) R)
    (x : spinWindow o (spinRadius 1 (b i))) (hx : x.1 = o)
    (Y : spinWindow ((T.grid i).index o) (spinRadius 1 (b (i+1))))
    (D : SpinAuxiliary T.L (spinRadius 1 (b i)) n)
    (hDb : D.b = b i) (hσ : 0 < D.σ)
    (hclip : |spinNoise D.b| *(2*D.σ^20) ≤ 1/2)
    (hCov : D.ops.cov = foldKernel ((spinAux T.L (spinRadius 1 (b i))).per 0).lift
      ((spinAux T.L (spinRadius 1 (b i))).per 0).proj (T.C i))
    (hS : ∀ y : (spinAux T.L (spinRadius 1 (b i))).Grp 1,
      (T.grid i).index o + ((spinAux T.L (spinRadius 1 (b i))).per 1).lift y ∈
        spinWindow ((T.grid i).index o) (spinRadius 1 (b (i+1))))
    (hs : ScalarTransferAt X T.grid b β (i := i) (spinWindow o (spinRadius 1 (b i)))
      (spinWindow ((T.grid i).index o) (spinRadius 1 (b (i+1)))) o D 1 Cd 4)
    (htail : 2*Real.exp (-T.a*(spinRadius 1 (b i) : ℝ))*T.M*(1+2*R)^2+
      2*T.M*(1+3*R)*(R*Real.exp (-c*((spinRadius 1 (b i) : ℝ)/10))) ≤ spinNoise (b i)^3)
    (hsizeK : ((n : ℝ)-1)*T.M*(3+2*R)^2*(1+2*R)^2 ≤ Ksize) :
    let δ := spinCommonDelta T.grid T.C c i o u
    let S := spinWindow o (spinRadius 1 (b i))
    let S' := spinWindow ((T.grid i).index o) (spinRadius 1 (b (i+1)))
    let ν := X.locMarginal (n := n) T.grid b β (i+1)
    let F := fun q : S → Amb n => u.sum (fun y a =>
      a • spinLinear 1 (spinSharp x (spinRadius 1 (b i)) (T.row 0 i y)) q)
    let q := fun v => u.sum (fun y a => a*pushRow
      (fun z : S => inputLabel (T.grid i) o z.1)
      (spinSharp x (spinRadius 1 (b i)) (T.row 0 i y)) v)
    let lead := ((n : ℝ)-1)*spinNoise (b i)^2*(∑ y, ∑ z, q y*D.ops.cov y z*q z)
    let size := fun V => (spinSize Y (b (i+1)) J (spinRestrict (X.per (i+1)) S' V)).toReal
    let good := {V : Config (X.Grp (i+1)) n |
      spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1)) S' V)}
    ContDiff ℝ 1 F →
    (∀ v : Config S n, ‖F (ambientConfig v)‖ ≤ Btest ∧
      ‖fderiv ℝ F (ambientConfig v)‖ ≤ Btest) →
    (∀ (V : Config S' n), spinGood (b (i+1)) 3 V →
      let P := stepPoint (b i) (b (i+1)) J D T.φ o x Y hS V
      IsProbabilityMeasure P.law ∧
      (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (S → Amb n) → E),
        D.predict (T.grid i) (fun q => f (fun y => q (P.inLabel y))) P.output =
          ∫ z, f (ambientConfig (P.q z)) ∂P.law) ∧
      |spinContractedCovariance P.law (fun z => F (ambientConfig (P.q z)))
        (fun z => F (ambientConfig (P.q z)))-lead| ≤
        Ca*(spinNoise (b i)^4*δ^2*P.outputSize^6+spinNoise (b i)^5)) →
    Integrable (fun V => size V^6) ν → (∫ V, size V^6 ∂ν) ≤ Ksize →
    ν goodᶜ ≤ ENNReal.ofReal (spinNoise (b i)^3) →
    |u.sum (fun x a => u.sum (fun y a' => a*a'*
      spinCovError X T.grid b β T.C (fun x q => spinRankOne (Dpred.eval (X.per (0+i)) i x q))
        x y))| ≤
      26*(commonBudget n R T.M A' Btest Ca Ksize Cd)^2 *
        (spinNoise (b i)^4*δ+spinNoise (b i)^5) := by
  classical
  intro δ S S' ν F q lead size good hF hBound hPoint hSix hSix' hBad
  let K := commonBudget n R T.M A' Btest Ca Ksize Cd
  let Lc := ((n : ℝ)-1)*T.M*(3+2*R)^2
  let E := 4*Cd*Btest^2*(1+Fintype.card (Fin 1 → Fin n))
  have hn' : 0 ≤ (n : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hV := T.cov_pos
  have hLc : 0 ≤ Lc := by dsimp [Lc]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hbudget : 1+|A'|+Btest+(1+2*R)+Lc+E+Ca*Ksize+Ca+Ksize+n = K := rfl
  have hδ := commonDelta_bounds hR.le hu hp
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans hδ.1
  have hδR : δ ≤ 1+2*R := hδ.2
  have hK : 1 ≤ K := by linarith [abs_nonneg A',mul_nonneg hCa.le hKs.le,
    hnn]
  have hcomp : X.IsCompatible T.grid (i+1) := fun k hk => hX k (by omega)
  have hLead := leading_form T X hX hi (b i) c R hc hR hb hRad hLong o x hx u hu hp
    D hCov htail (by omega : 1 ≤ n)
  have hL : |lead| ≤ Lc*spinNoise (b i)^2*δ^2 := hLead.1
  have hLeadSize : |lead| ≤ Ksize*spinNoise (b i)^2 := by
    calc
      _ ≤ Lc*spinNoise (b i)^2*δ^2 := hL
      _ ≤ Ksize*spinNoise (b i)^2 := by
        rw [show Lc*spinNoise (b i)^2*δ^2 = (Lc*δ^2)*spinNoise (b i)^2 by ring]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀ hδR 2) hLc).trans hsizeK
  have hg := (noise_pos (zero_lt_one.trans hb)).le
  have hg₁ : spinNoise (b i) ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb.le)
  have hC := actual_companion_covariance hn hcomp hr T.φ rfl o D x Y hS
    J Btest Ca Ksize Cd 4 δ lead hBt.le hCa.le hKs.le hCd.le
    (by rwa [hDb]) hσ hclip F hF hBound hs hLeadSize hPoint hSix hSix' hBad
  have hPow : (b i)^(-(4:ℝ)) ≤ spinNoise (b i)^5 := by
    rw [Real.rpow_neg (zero_lt_one.trans hb).le,Real.rpow_ofNat]
    have h8 : spinNoise (b i)^8 = (b i^4)⁻¹ := by
      rw [show (8:ℕ) = 2*4 by decide,pow_mul,noise_sq (zero_lt_one.trans hb),inv_pow]
    rw [← h8]
    exact pow_le_pow_of_le_one hg hg₁ (by decide)
  have hC' : |(∫ V, spinContractedCovariance (X.locBelow T.grid b β i V)
      (fun q => F (ambientConfig (spinRestrict (X.per i) S q)))
      (fun q => F (ambientConfig (spinRestrict (X.per i) S q))) ∂ν)-lead| ≤
      K*(spinNoise (b i)^4*δ^2+spinNoise (b i)^5) := by
    refine hC.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hPow hE
    have h₂ := mul_le_mul_of_nonneg_right
      (show Ca*Ksize ≤ K by linarith [abs_nonneg A',hnn])
      (show 0 ≤ spinNoise (b i)^4*δ^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right
      (show E+Ca+Ksize ≤ K by linarith [abs_nonneg A',mul_nonneg hCa.le hKs.le,
        hnn]) (pow_nonneg hg 5)
    change E*(b i)^(-(4:ℝ))+Ca*Ksize*spinNoise (b i)^4*δ^2+
      (Ca+Ksize)*spinNoise (b i)^5 ≤ _
    nlinarith only [h₁,h₂,h₃]
  have hClose := close_common_step_at hn hcomp hr Dpred hTest hMom hi.le o u hu hAnc
  have hπ (V : Config (X.Grp (i+1)) n) :
      LocHistoryProof.bayesKernel (n := n) X T.grid b β i V = X.locBelow T.grid b β i V :=
    LocHistoryProof.bayes_eq_below X T.grid b β BlockKernel.proof T.A (by omega) hr i (by omega) V
  have hBoundK : Btest ≤ K := by linarith [abs_nonneg A',mul_nonneg hCa.le hKs.le,
    hnn]
  have hLeadK : lead ≤ K*spinNoise (b i)^2*δ^2 := (le_abs_self _).trans
    (hL.trans (by
      gcongr
      linarith [abs_nonneg A',mul_nonneg hCa.le hKs.le,hnn]))
  have hFone : SpinCOne F := ⟨Set.univ,isOpen_univ,hF.contDiffOn,fun _ => Set.mem_univ _⟩
  have hG : StronglyMeasurable (fun q : Config (X.Grp i) n =>
      F (ambientConfig (spinRestrict (X.per i) S q))) :=
    ((continuous_config hFone).comp (show Continuous (spinRestrict (X.per i) S (n := n)) from
      continuous_pi fun y => continuous_apply _)).stronglyMeasurable
  have hCmp := hLead.2
  have hCmp' := hCmp.trans (mul_le_mul_of_nonneg_right
    (show (n:ℝ)-1 ≤ K by linarith [abs_nonneg A',mul_nonneg hCa.le hKs.le]) (pow_nonneg hg 5))
  have hClose' := hClose x hx c K lead hK
    (by linarith [le_abs_self A',mul_nonneg hCa.le hKs.le,hnn])
    hg hg₁ hδ₀
    (hδR.trans (by linarith [abs_nonneg A',mul_nonneg hCa.le hKs.le,
      hnn]))
    hG (fun q => (hBound _).1.trans hBoundK) hLeadK
    (by simp_rw [hπ]; exact hC') hCmp'
  rw [Nat.zero_add]
  exact hClose'

end SigmaModel.SpinSameAncestor
