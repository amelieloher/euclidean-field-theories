module

public import SigmaModel.Proofs.Drift.TorusMatch.SpatialFrame
import all SigmaModel.Proofs.Drift.TorusMatch.PolynomialDerivative
import all SigmaModel.Proofs.Drift.TorusMatch.Approximation
import all SigmaModel.Proofs.Step.LowKernels.Orders
import SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Step.FormalBounds.Assembly
import SigmaModel.Proofs.Step.FormalBounds.Parts
import SigmaModel.Proofs.Step.Orders.Proof
import SigmaModel.Proofs.Tools.GramNorm.Gram

/-!
# The regular tower's common-chart cumulants and lifted moving-anchor
cumulants through order four, L2231–2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalContraction LowKernelEstimates FormalBoundsEstimates

private theorem plane_second_summable
    {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (hO : O.IsAdapted 𝒞 g sym κ C ε ε') (hsym : sym.Nonempty)
    (n : ℕ) {h N : ℝ} (hh : 0 < h)
    (a : PolyCoef) (ha : InBox (fun _ => h) (fun _ => N) a) (y : Lattice) :
    let I := formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
    Summable (fun m => |MvPowerSeries.coeff m (I.second y)|) := by
  obtain ⟨r,B,hr,hB⟩ := StepSymmetry.regular_small hO
  let D := max B N
  obtain ⟨q,E,hq,hE,hbound⟩ := FormalBounds.proof n g.side 𝒞.c₀ r D
    (fun _ => h) hr (fun _ => hh)
  have h := hbound g sym hO.regular.grid.lawful rfl hsym Lattice Lattice
    Periods.plane Periods.plane (plane_coarse g) O a
    (bound_mono_ops hB (le_max_left _ _)) (box_mono ha (fun _ _ => le_max_right _ _))
  have hnorm := Tools.normLe_weight_mono (h.2.1 y).2.2.1 (fun _ => zero_le_one)
    (anchorWeight_one_le g Periods.plane Periods.plane hq.le y)
  have hletter (s : Sym2 (Leg Lattice Lattice)) : letterWeight (fun _ => 1) s = 1 := by
    induction s using Sym2.ind with
    | _ a b => simp [letterWeight]
  have hs := (Tools.normLe_weightedSum hnorm).1
  simpa [hletter,Finsupp.prod,formalInput,StepOps.fold_plane] using hs

/-- Uniform estimates for both common-chart cumulants after changing to
the moving plane anchor, including the first scale derivative. -/
theorem tower_frame_match (d : ℕ) (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (hL : 8 ≤ L) (𝒞 : StepClass) (h : ℝ) (hh : 0 < h)
    (σ : ℕ → ℕ → ℝ) (K : ℝ) (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (hv : 𝒞.IsValid) (hg : (ordinaryGrid φ L).IsRegular 𝒞.A) :
    ∃ E a : ℝ, 0 < E ∧ 0 < a ∧
      ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ)
        (C₀ : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef),
      𝒯.n = d+1 → 𝒯.grid = (fun _ => ordinaryGrid φ L) → 𝒯.sym = Finset.univ →
      𝒯.IsRegular 𝒞 κ C₀ ε → (∀ i, CoefBound (𝒯.poly i) σ K) →
      ∀ i (s : ℕ) [NeZero s], 3 ≤ s → ∀ y : Lattice,
      let P := Periods.square s s
      let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
      let J := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
      let S (v : Site s s → Amb d) := driftEvalFormalOuter (I.second y) (v ∘ P.proj)
      let H (v : Site s s → Amb d) := driftEvalFormalOuter (I.fourth y) (v ∘ P.proj)
      ∀ v : Site s s → Amb d, ‖v‖ ≤ 1/4 →
        |driftEvalFormalOuter (J.second (P.proj y)) v - S (relativeField v (P.proj y))| ≤
          E*Real.exp (-a*s) ∧
        |driftEvalFormalOuter (J.fourth (P.proj y)) v -
          (fderiv ℝ S (relativeField v (P.proj y)) (relativeVelocity v (P.proj y)) +
            H (relativeField v (P.proj y)))| ≤ E*Real.exp (-a*s) := by
  obtain ⟨B,a,hB,ha,hcmp⟩ := tower_spatial_match d φ L hL 𝒞 h hh σ K hσ hv hg
  let D := 1+derivativeConstant 4*12
  have hD : 1 ≤ D := by
    unfold D
    apply le_add_of_nonneg_right
    unfold derivativeConstant
    positivity
  refine ⟨D*B,a,mul_pos (zero_lt_one.trans_le hD) hB,ha,?_⟩
  intro 𝒯 κ C₀ ε hn hg' hs' hreg hbox i s _ hs y
  dsimp only
  intro v hv'
  let P := Periods.square s s
  let T := Periods.square (L*s) (L*s)
  let g := ordinaryGrid φ L
  let N := max K 0
  have hN : 0 ≤ N := le_max_right _ _
  have hσ' (p : ℕ × ℕ) (hp : p ∈ polyOrders) : 2*h ≤ positiveRates σ p := by
    simpa [positiveRates, show 0 < σ p.1 p.2 by linarith [hσ p hp]] using hσ p hp
  have hO := hreg.adapted i
  rw [hg',hs'] at hO
  have hbox' := box_mono (coef_inBox (hbox i)) (fun _ _ => le_max_left K 0)
  let I := formalInput (d+1) 𝒞.c₀ Finset.univ g (𝒯.ops i) (𝒯.poly i)
    Periods.plane Periods.plane
  let J := formalInput (d+1) 𝒞.c₀ Finset.univ g (𝒯.ops i) (𝒯.poly i) T P
  have hOrd := FormalOrders.proof 𝒞 g (𝒯.ops i) Finset.univ (κ i) (C₀ i)
    (ε i) (ε (i+1)) hO (d+1) (𝒯.poly i) (positiveRates σ) N (positiveRates_pos σ) hbox'
  have hI := hOrd Lattice Lattice Periods.plane Periods.plane (plane_coarse g) y
  have hJ := hOrd _ _ T P (ObsFold.square_coarse φ L s) (P.proj y)
  have hsum := plane_second_summable hO Finset.univ_nonempty (d+1) hh
    (𝒯.poly i) (cutPoly_box hh.le hσ' hbox' 0).1 y
  have hframe := exact_frame_jets hO Finset.univ_nonempty T P (ObsFold.square_coarse φ L s)
    (d+1) hh hN hσ' (𝒯.poly i) hbox' (commonPole d) (commonPole_norm d)
    (pad ∘ v) (fun _ => pad_tangent_eq _) (P.proj y) (P.proj y)
  have hff := exact_outer_frame J (P.proj y) (P.proj y) v
    hJ.2.2.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.2 hframe
  have hCmp := hcmp 𝒯 κ C₀ ε hn hg' hs' hreg hbox i s hs y
  dsimp only at hCmp
  have hCmp' (u : Site s s → Amb d) (hu : ‖u‖ ≤ 1) :
    |driftEvalFormalOuter (I.second y) (u ∘ P.proj) -
      driftEvalFormalOuter (J.second (P.proj y)) u| ≤ B*Real.exp (-a*s) ∧
    |driftEvalFormalOuter (I.fourth y) (u ∘ P.proj) -
      driftEvalFormalOuter (J.fourth (P.proj y)) u| ≤ B*Real.exp (-a*s) := by
    simpa only [FormalTower.input,hn,hg',hs',hreg.c₀_eq] using hCmp u hu
  have hb := frame_spatial_bound P.proj J (P.proj y) (P.proj y)
    hI.2.2.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.1 hsum hCmp' v hv' hff
  dsimp only at hb
  simp only [FormalTower.input,hn,hg',hs',hreg.c₀_eq]
  refine ⟨hb.1.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hB.le hD) (Real.exp_nonneg _)),?_⟩
  simpa only [D,mul_assoc] using hb.2

end SigmaModel.DriftTorusMatch
