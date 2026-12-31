module
public import SigmaModel.Proofs.Pred.Supremum.Estimate
public import SigmaModel.Proofs.Pred.Supremum.EdgeWeight
public import SigmaModel.Proofs.Pred.Supremum.Threshold
public import SigmaModel.Proofs.Pred.WeightedInverse.Weighted
public import SigmaModel.Proofs.Pred.MassiveGreen.Proof

/-! CutSupremum, P2:L2411–2433. -/

public section
namespace SigmaModel
open SigmaModel.Compact SigmaModel.Pred
open PredSup

private theorem unweight_bound {χ : Lattice → ℝ} (hχ : ∀ x, 1 ≤ χ x)
    {X : Type} (p : X → Lattice) (f : X → ℝ) {F : ℝ}
    (hF : ∀ x, |χ (p x)*f x| ≤ F) : ∀ x, |f x| ≤ F := by
  intro x
  have h := hF x
  rw [abs_mul, abs_of_nonneg (by linarith [hχ (p x)])] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (hχ (p x))).trans h

private theorem rowMass_mono {X Y : Type} {K : X → Y → ℝ} {r s : ℝ}
    (hK : RowMass K r) (hrs : r ≤ s) : RowMass K s :=
  fun x => ⟨(hK x).1, (hK x).2.trans hrs⟩

theorem CutSupremum.proof : CutSupremum.Stmt := by
  intro φ hφ c B rate hc hB hr
  have hInverse := CutWeightedInverse.proof
  have hMassive := CutMassiveGreen.proof
  obtain ⟨aW, U, haW, _, hU, hW⟩ := hInverse c B rate hc hB hr
  obtain ⟨b, CG, hb, hCG, hG⟩ := hMassive c B rate hc hB hr
  obtain ⟨BQ, hBQ, hQ⟩ := CompactGridFacts.Q_uniform hφ
  let a := min aW b
  let A := 2*Real.exp b*(CG+1)
  let D := Real.exp (3*a)*BQ
  let C := supConstant A U D + gradConstant A U D
  have ha : 0 < a := lt_min haW hb
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hCs : 0 < supConstant A U D := by unfold supConstant; positivity
  have hCg : 0 < gradConstant A U D := by unfold gradConstant; positivity
  refine ⟨a, C, ha, by dsimp [C]; positivity, ?_⟩
  intro E edgeRate hE he
  let R := 2*E*(∑' x : Lattice, Real.exp (-(edgeRate/2)*stepNorm x))
  have hR : 0 ≤ R := mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  obtain ⟨L₁, hL₁, hthreshold⟩ := log_side_threshold (A*R) (by positivity)
  obtain ⟨L₂, hL₂⟩ := exists_nat_gt (2*a/edgeRate)
  refine ⟨max L₁ L₂, by omega, ?_⟩
  intro g hg hL κ K J hForm hPrecision hDiv hJ u f v hSolve
    z H a' f₂ fSup v₂ vSup hH ha' haa hf₂ hfSup hv₂ hvSup χ hF hV M
  have hLL : 80 ≤ g.L := by omega
  have hLmin : 2 ≤ g.L := by omega
  have hLp : (0:ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hχ (x : Lattice) : 0 < χ x := weight_pos _ _ _ _ _
  have hχ₁ (x : Lattice) : 1 ≤ χ x := weight_ge_one ha' hH _ _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM' : (g.L:ℝ)*f₂+v₂ ≤ M := by
    dsimp [M]
    linarith [show 0 ≤ (g.L:ℝ)^2*fSup by positivity,
      show 0 ≤ (g.L:ℝ)*vSup by positivity]
  have haW' : a' ≤ aW := haa.trans (min_le_left _ _)
  have hb' : a' ≤ b := haa.trans (min_le_right _ _)
  have hrate : a' / (g.L:ℝ) ≤ edgeRate/2 := by
    have hh : (L₂:ℝ) ≤ g.L := by exact_mod_cast (show L₂ ≤ g.L by omega)
    have h' : 2*a/edgeRate ≤ g.L := hL₂.le.trans hh
    have h'' := (div_le_iff₀ he).1 h'
    apply (div_le_iff₀ hLp).2
    nlinarith
  obtain ⟨_, hEnergy⟩ := hW g.L hLmin (g.liftA φ K) hPrecision
  obtain ⟨hu₂, hg₂, henergy⟩ := hEnergy u f v hSolve z H a' f₂ fSup v₂ vSup
    hH ha' haW' hf₂ hfSup hv₂ hvSup hF hV
  have huData : WeightedData id χ u (U*M*g.L) (U*M*g.L) := by
    apply weighted_data_of_sqrt (by positivity) hu₂
    apply (div_le_iff₀ hLp).1
    have hh : Real.sqrt (∑' x, (χ x*u x)^2) / g.L ≤ U*((g.L:ℝ)*f₂+v₂) :=
      le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) henergy
    exact hh.trans (mul_le_mul_of_nonneg_left hM' hU.le)
  have hgData : WeightedData Prod.fst χ (grad u) (U*M) (U*M) := by
    apply weighted_data_of_sqrt (by positivity) hg₂
    have hh : Real.sqrt (∑' e : Edge, (χ e.1*grad u e)^2) ≤ U*((g.L:ℝ)*f₂+v₂) :=
      le_trans (le_add_of_nonneg_left (by positivity)) henergy
    exact hh.trans (mul_le_mul_of_nonneg_left hM' hU.le)
  obtain ⟨G, hInv, hGabs, hGsq, hG₂, hG₁, hD₂, hDD₁⟩ :=
    hG g.L hLmin κ hForm
  have hGN : GreenNorms g.L b CG G := ⟨hGabs, hGsq, hG₂, hG₁, hD₂, hDD₁⟩
  have hGR : GreenRows g.L A χ G := green_rows hLmin ha' hb' hCG z H hGN
  have hJw := edge_weighted_mass (by omega : 0 < g.L) ha' hE.le he hrate z H J hJ
  have hQw := weighted_block_row hφ hQ hg hLL ha' z H
  have hQD : Real.exp (3*a')*BQ/(g.L:ℝ)^2 ≤ D/(g.L:ℝ)^2 := by
    dsimp [D]
    gcongr
  have hQrow := rowMass_mono hQw.1 hQD
  have hQcol := rowMass_mono hQw.2 hQD
  have hJplain : RowMass J (R/g.L) := by
    have hh := (edge_weighted_mass (by omega : 0 < g.L) (a := 0) (by norm_num)
      hE.le he (by simpa using (show 0 ≤ edgeRate/2 by positivity)) z 0 J hJ).1
    have heq : conjugate (weight g.L 0 z 0) Prod.fst Prod.fst J = J := by
      funext e f
      simp [conjugate, weight]
    rw [heq] at hh
    exact hh
  have hQplain := block_row_mass hφ hQ hg hLL
  have hκabs : Summable (fun x => |κ x|) := by
    apply ((summable_step_exp hr).mul_left B).of_nonneg_of_le (fun x => abs_nonneg _)
    intro x
    have hh := hForm.2.2.1 0 x
    simpa only [convKer, sub_zero, zero_sub, ObsLoads.stepNorm_neg] using hh
  have hGplain : Summable (fun x => |G x|) := by
    have h := hGabs [] (by simp)
    apply h.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_)
    simp only [latticeDiff]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  have hrep := representation hDiv hSolve hInv (rowMass_conv hκabs) (rowMass_conv hGplain)
    hJplain hQplain (unweight_bound hχ₁ id u huData.2.2)
    (unweight_bound hχ₁ id f hF.2.2) (unweight_bound hχ₁ Prod.fst v hV.2.2)
  obtain ⟨hsmall₁, hsmall₂⟩ := hthreshold g.L (by omega)
  have hinput : EstimateInput g.L χ A U D R (blockKernel g φ) J G u f v f₂ fSup v₂ vSup :=
    ⟨hLmin, hχ, hA, hU, hD.le, hR, hf₂, hfSup, hv₂, hvSup, huData, hgData, hF, hV,
      hQrow, hQcol, hJw.1, hJw.2, hGR, hsmall₁, hsmall₂, hrep⟩
  obtain ⟨hs, hd⟩ := uniform_estimate hinput
  refine ⟨fun x => (hs x).trans ?_, fun hv e => (hd hv e).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCg.le) hM
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCs.le) hM) hLp.le

end SigmaModel


