module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalNoiseBounds
public import SigmaModel.Proofs.Step.WindowRetained.RegionalJetEnvelope
public import SigmaModel.Proofs.Step.WindowRetained.LongOriginCharges
public import SigmaModel.Proofs.Step.WindowRetained.LongPairSum
public import SigmaModel.Proofs.Step.WindowRetained.WeightedCovarianceBound
public import SigmaModel.Proofs.Step.WindowRetained.InteriorGeometry
public import SigmaModel.Proofs.Step.WindowRetained.WindowSetup

/-! The integrated covariance of an outer origin is exponentially small:
a connected pair must contain a long displacement, LowWindowRetainedBound, L2050–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory LowExpansionAux

@[expose] noncomputable def originCountConstant (K : ℝ) := 1+Real.exp 1*K+1125*(20*K+1)^2

@[expose] def covarianceEnvelopeConstant (M N : ℝ) :=
  9*N*((9:ℝ)^11*(Nat.factorial 8:ℝ)) + ((9:ℝ)^11*(Nat.factorial 8:ℝ))*(9*M)^2

theorem physical_far_bound (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K J₀ : ℝ) (s : ℕ) (U M N : ℝ),
      1 ≤ K → 1 ≤ U → 0 ≤ M → 0 ≤ N →
      100 ≤ J₀ → C ≤ J₀ → 2*C*K ≤ J₀ →
      450*covarianceEnvelopeConstant M N*(originCountConstant K)^7*(Real.exp 1*K) ≤ J₀ →
      81600014 ≤ s → 1200003 ≤ s → X₀.IsLarge s J₀ →
      RetainedBasic n X₀ K → PlaneGaussianInputs n X₀ K →
      ∀ Y (L : Finset (StepLabel Lattice Lattice)),
        let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
        let P := Periods.plane.ball X₀.M' Y
        let B := paddedRegion X Y
        let E := Periods.plane.bondsIn P
        (∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P) →
        P ⊆ B →
        PhysicalIntegrability X B P Y L →
        RegionalNoiseBounds (n := n) X₀ Y U K M N →
        (∀ Z : X.free B ∅ × Fin n → ℝ,
          RegionalJetEnvelope X₀ Y L Z (regionalScale X₀ Y U K Z)) →
        ∀ o, (X₀.M':ℝ)/2 < Periods.plane.dist Y o →
          Periods.plane.SmoothLe 8 X₀.u' Y E
            (fun V => integralCovariance (X.noise n B ∅)
              (originFirst X B P Y L Y 0 V) (originFirst X B P Y L o 0 V)) (X₀.eps^6) := by
  obtain ⟨C,hC,hlong⟩ := long_origin_charge n
  refine ⟨C,hC,?_⟩
  intro X₀ K J₀ s U M N hK hU hM hN hJ hJC hrate hJ' hs hs' hX hbasic hG Y L
    X P B E hL hPB hphys hnoise hjet o ho
  let S := originLabels L Y 0
  let T := originLabels L o 0
  let μ := X.noise n B ∅
  let v := fun Z : X.free B ∅ × Fin n → ℝ => regionalScale X₀ Y U K Z^600000
  let D := covarianceEnvelopeConstant M N*X₀.big^81600000*X₀.b^1200000
  have hD : 0 ≤ D := by dsimp [D,covarianceEnvelopeConstant]; positivity
      [hX.normal.strength,hX.normal.big]
  have hu := hX.ratioU.1.trans_le hX.ratioU.2.1
  have hS : Periods.plane.sites E ⊆ P := gather_sites_subset X₀ Y
  have hw (a : StepLabel Lattice Lattice) : 0 ≤ labelCharge X a := labelCharge_nonneg X a
  have horder (p : Lattice) (a : StepLabel Lattice Lattice) (ha : a ∈ originLabels L p 0) :
      a.order = 2 := by
    obtain ⟨_,k,hk,R,rfl⟩ := mem_filter.mp ha
    simp [StepLabel.order,((ordinaryKinds_mem 0 k).mp hk).1]
  let f (a b : StepLabel Lattice Lattice) (V : Config Lattice n) :=
    integralCovariance μ (labelValue X B P Y a V) (labelValue X B P Y b V)
  have hcov (a : StepLabel Lattice Lattice) (ha : a ∈ S) (b : StepLabel Lattice Lattice)
      (hb : b ∈ T) : Periods.plane.SmoothLe 8 X₀.u' Y E (f a b) (D*labelCharge X a*labelCharge X
          b) := by
    have ha' := origin_labels_mem L Y 0 ha
    have hb' := origin_labels_mem L o 0 hb
    have HH := weighted_covariance_bound X B P Y (labelValue X B P Y a) (labelValue X B P Y b)
      (hphys.label a ha') (hphys.label b hb') (hphys.product a ha' b hb') v
      (labelCharge X a) (labelCharge X b) (M*X₀.big^40800000*X₀.b^600000)
      (N*X₀.big^81600000*X₀.b^1200000) (hw a) (hw b) hu hS
      (fun Z => by dsimp [v,regionalScale]; positivity [hX.normal.big,hX.normal.strength])
      hnoise.mean_int hnoise.pair_int hnoise.mean hnoise.pair
      (fun Z => (hjet Z).label a ha' (horder Y a ha))
      (fun Z => (hjet Z).label b hb' (horder o b hb))
    convert HH using 1 <;> try rfl
    dsimp [D,covarianceEnvelopeConstant]
    simp only [mul_pow,← pow_mul,Nat.reduceMul]
    ring
  let long (p : Lattice) (a : StepLabel Lattice Lattice) :=
    ¬ X.supp a ⊆ wide X.g X.T' X.M 22 {p}
  have hzero (a : StepLabel Lattice Lattice) (ha : a ∈ S) (b : StepLabel Lattice Lattice)
      (hb : b ∈ T) (hs₁ : ¬ long Y a) (hs₂ : ¬ long o b)
      (V : Config Lattice n) (hV : ∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X₀.u') : f a b V = 0 := by
    have disj := outer_short_support_disjoint X rfl hG.read.grid
      (by exact_mod_cast hbasic.side) (hJ.trans hX.range.2) hX.ratioM.2 ho
    exact hphys.separation a (origin_labels_mem L Y 0 ha) (horder Y a ha)
      b (origin_labels_mem L o 0 hb) (horder o b hb)
      (disj.mono (by simpa [long] using hs₁) (by simpa [long] using hs₂)) V hV
  have hsum := connected_long_sum S T (long Y) (long o) (labelCharge X) hw D hD f hu hcov hzero
  have hidentity (V : Config Lattice n) (hV : ∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X₀.u') :
      (∑ a ∈ S, ∑ b ∈ T, f a b V) =
      integralCovariance μ (originFirst X B P Y L Y 0 V) (originFirst X B P Y L o 0 V) :=
    (origin_covariance_sum X B Y L V Y o 0 0
      (fun a ha => (hphys.label a ha).integrable V hV)
      (fun a ha b hb => (hphys.product a ha b hb).integrable V hV)).symm
  apply smoothLe_mono_real (Tools.smoothLe_congr_test hu hsum hidentity)
  let A := originCountConstant K
  let R := A*X₀.big^2
  have hA : 1 ≤ A := by
    dsimp [A,originCountConstant]
    linarith [show 0 ≤ Real.exp 1*K by positivity,show 0 ≤ 1125*(20*K+1)^2 by positivity]
  have hexp : 0 ≤ Real.exp 1*K := mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans hK)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hX.normal.big)
  have hcc := regional_volume (n := n) X₀ hK (by linarith : 1 ≤ J₀) hX hbasic Y
  have hPB' : (P.card:ℝ) ≤ R := by
    have h := (by exact_mod_cast card_le_card hPB : (P.card:ℝ) ≤ B.card).trans hcc.blocks
    exact h.trans (by dsimp [R,A,originCountConstant]; gcongr; linarith only [hexp])
  have hsite : ((X.sites P).card:ℝ) ≤ R := by
    have h := (by exact_mod_cast card_le_card (ExpMarginals.sites_mono X hPB) :
      ((X.sites P).card:ℝ) ≤ (X.sites B).card).trans hcc.sites
    exact h.trans (by dsimp [R,A,originCountConstant]; gcongr; linarith only [hexp])
  have hcoef := plane_coef_bound hbasic.plane hK
  have hc (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      Summable (ExpPolynomialTerms.charge X.poly p) ∧
      ∑' r, ExpPolynomialTerms.charge X.poly p r ≤ R := by
    obtain ⟨h,h'⟩ := plane_charge_bound hbasic.plane hK p hp
    exact ⟨h,h'.trans (by
      have ha : Real.exp 1*K ≤ A := by
        dsimp [A,originCountConstant]
        linarith only [show 0 ≤ 1125*(20*K+1)^2 by positivity]
      exact ha.trans (le_mul_of_one_le_right (zero_le_one.trans hA)
        (one_le_pow₀ hX.normal.big)))⟩
  have htot (p : Lattice) : ∑ a ∈ originLabels L p 0, labelCharge X a ≤ 15*R^6 :=
    origin_charge_bound X hG.read.grid (FormalContraction.plane_coarse X₀.g) P p 0 R
      hR hPB' hsite hc L hL
  have hshort (p : Lattice) : ∑ a ∈ longOriginLabels X L p, labelCharge X a ≤
      15*R*(Real.exp 1*K)*Real.exp (-K⁻¹*(X₀.M/C)/2) :=
    (hlong X P p K hG.read.grid (FormalContraction.plane_coarse X₀.g) hG.read.side
      (hJC.trans hX.range.1) hK hcoef L hL).trans (by
        change 15*((X.sites P).card:ℝ)*(Real.exp 1*K)*Real.exp (-K⁻¹*(X₀.M/C)/2) ≤ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsite (by norm_num)) hexp)
          (Real.exp_nonneg _))
  let q := (2*C*K)⁻¹
  have hh : J₀⁻¹ ≤ q := inv_anti₀ (by positivity) hrate
  have heq : -K⁻¹*(X₀.M/C)/2 = -q*X₀.M := by
    dsimp [q]
    field_simp [show K ≠ 0 by positivity,show C ≠ 0 by positivity]
  have habs := spatial_tail_absorb hX (by linarith)
    (show 0 ≤ 450*covarianceEnvelopeConstant M N*A^7*(Real.exp 1*K) by
      dsimp [covarianceEnvelopeConstant]; positivity)
    hJ' (a := 81600014) (b := 1200000) (c := q) hs hs' hh
  calc
    _ ≤ D*(15*R*(Real.exp 1*K)*Real.exp (-K⁻¹*(X₀.M/C)/2))*(15*R^6) +
          D*(15*R^6)*(15*R*(Real.exp 1*K)*Real.exp (-K⁻¹*(X₀.M/C)/2)) := by
      let F (p : Lattice) := @Finset.filter _ (long p)
        (fun a => Classical.propDecidable (long p a)) (originLabels L p 0)
      have hl (p : Lattice) : 0 ≤ ∑ a ∈ F p, labelCharge X a :=
        sum_nonneg fun a _ => hw a
      have ht (p : Lattice) : 0 ≤ ∑ a ∈ originLabels L p 0, labelCharge X a :=
        sum_nonneg fun a _ => hw a
      have hlong' (p : Lattice) :
          ∑ a ∈ F p, labelCharge X a ≤
            15*R*(Real.exp 1*K)*Real.exp (-K⁻¹*(X₀.M/C)/2) := by
        have heq : F p = longOriginLabels X L p := by
          ext a
          simp only [F,longOriginLabels,mem_filter,long]
        rw [heq]
        exact hshort p
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (hlong' Y) hD) (htot o) (ht o)
          (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (htot Y) hD) (hlong' o) (hl o)
          (by positivity))
    _ = (450*covarianceEnvelopeConstant M N*A^7*(Real.exp 1*K))*
        X₀.big^81600014*X₀.b^1200000*Real.exp (-q*X₀.M) := by
      rw [heq]
      dsimp [D,R]
      simp only [mul_pow,← pow_mul,Nat.reduceMul]
      ring
    _ ≤ _ := habs

end SigmaModel.WindowRetained
