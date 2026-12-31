module

public import SigmaModel.Proofs.Del.RefinementEstimates.TowerCurvature
public import SigmaModel.Proofs.Del.RefinementEstimates.Continuum
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: estimates for either sample
P2:L4423–4466. Chord and residual bounds pass to the interior curvature
and then to the continuum field.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del Stiff

/-- The three step budgets for the chord, residual and nodal value increments. -/
abbrev StepBudgets {L : ℕ} (r : Rules 3 L) (rate A t₀ M B : ℝ) (k m : ℕ) (b : ℕ → ℝ) :=
  let q := valueRate L
  ∀ j < k,
    let d := r.τzero*q^j
    let E := reverseAccuracy L r.τzero t₀ (j+1)+r.Cquad/2*d^2+r.Cquad*Real.exp (-rate*m)
    0 ≤ reverseAccuracy L r.τzero t₀ (j+1) ∧
    (r.Cpred/L)*d+2*E ≤ r.τzero*q^(j+1) ∧
    r.Cpred/(L : ℝ)^2*(M*(q^2)^j+r.Cquad/b (j+1)+
      2*A*CompactMargins.expMass (rate/2)*Real.exp (-(rate/2)*m)) +
      A*CompactMargins.expMass (rate/2)*
        (E+(1+r.B*CompactMargins.expMass r.aPred)*Real.exp (-(rate/2)*m)) ≤ M*(q^2)^(j+1) ∧
    E+r.B*(2/r.aPred)*CompactMargins.expMass (r.aPred/2)*d ≤ B*q^j

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- Uniform discrete estimates and the summed continuum estimates for one actual sample. -/
theorem one_sample {b₁ k s m b j : ℕ} {rate A c M C B η C₀ C_radius t₀ window rad : ℝ}
    (hr : r.Valid) (D : Chain (r.schedule H β R) hs) (hD : r.ChainValid D)
    (harg : 0 < rate ∧ rate ≤ r.ac ∧ 0 ≤ A ∧ 0 < c ∧ 0 ≤ M ∧ 0 ≤ C ∧ 0 ≤ B)
    (href : ReferenceRows D rate A c) (hSparse : StripVolume r.α C)
    (i : Fin ((r.schedule H β R).J+1)) (o : SiteTower (r.schedule H β R))
    (u v : SpinTower (r.schedule H β R))
    (hp : RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o u v)
    (hrad : 0 ≤ rad) (hs₀ : 1000*(rad+10)+(b : ℝ) ≤ s) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hwin : (s+k*(2*m+2) : ℕ) ≤ window)
    (hsize : ∀ l ≤ k,
      4*(L^k*(s+k*(2*m+2)))+1 ≤ (r.schedule H β R).sideAt false (depthLevel i l))
    (hbig : ∀ l ≤ k, 1000*(rad+10)/meshSpacing L l <
      (r.schedule H β R).sideAt false (depthLevel i l))
    (htail : ∀ l ≤ k, 2*A*CompactMargins.expMass (rate/2)*Real.exp (-(rate/2)*b) ≤
      meshSpacing L l^(9/5 : ℝ))
    (hM₀ : A*CompactMargins.expMass rate ≤ M)
    (hbudget : StepBudgets r rate A t₀ M B k m (fun l => D.b (depthLevel i l).val)) :
    let Q := chainSamples hs i o u
    let F := physicalCurvature rate r.cK A c r.τzero M (stripCoefficient L r.A r.E C)
    let C' := F (100*(rad+10)+1)
    let B' := 4*B+48*r.τzero
    (∀ l ≤ k, chordWindow (Q.origin l) (Nat.ceil (100*(rad+10)/meshSpacing L l))
        (r.τzero*meshSpacing L l^(9/10 : ℝ)) (Q.spin l)) ∧
    Q.curvature L j 0 (Nat.ceil (100*(rad+10)/meshSpacing L j)) ≤
      C'*meshSpacing L j^(4/5 : ℝ) ∧
    SlopeBound (rad+1) (slopeConstant L (F 9) B') (Q.field L j) ∧
    gradDistanceSq (rad+1) (Q.field L k) (Q.field L j) ≤
      summedGradient L (rad+1) C' B'*meshSpacing L j^(3/10 : ℝ) ∧
    ∀ z ∈ joinContDisk (rad+1),
      ‖Q.field L k z-Q.field L j z‖ ≤ summedValue L B'*meshSpacing L j^(9/10 : ℝ) := by
  obtain ⟨ha, har, hA, hc, hM, hC, hB⟩ := harg
  have hL : 1 < L := by have := hr.2.1; omega
  have hL₀ : 0 < L := by omega
  have hτ : 0 < r.τzero := by unfold Rules.Valid at hr; tauto
  have hwin₀ : 1000*(rad+10) ≤ (s : ℝ) := by
    linarith only [hs₀, Nat.cast_nonneg (α := ℝ) b]
  obtain ⟨hsteps, hnodes⟩ := tower_estimates hr D hD ha har hA (fun l => (href l).1)
    i k s m o u v hp hwin hsize hM₀ (B := B)
    (fun l hl => ⟨(hbudget l hl).1, (hbudget l hl).2.1, (hbudget l hl).2.2.1, (hbudget l hl).2.2.2⟩)
  have hlevels : TrackedBounds D i k s m o u M := by
    intro l hl
    have hq : meshSpacing L l^(9/5 : ℝ) = (((L : ℝ)^(-(9/10 : ℝ)))^2)^l := by
      convert meshSpacing_rpow_sq hL₀ l (9/10 : ℝ) using 2
      norm_num
    simpa only [hq, meshSpacing_rpow hL₀] using hsteps l hl
  let Q := chainSamples hs i o u
  let F := physicalCurvature rate r.cK A c r.τzero M (stripCoefficient L r.A r.E C)
  let B' := 4*B+48*r.τzero
  let d := 100*(rad+10)+1
  have hF (d' : ℝ) (hd' : 0 ≤ d') : 0 ≤ F d' := by
    have hK : 0 < r.cK := by unfold Rules.Valid at hr; tauto
    have hS : 0 ≤ stripCoefficient L r.A r.E C := by unfold stripCoefficient; positivity
    exact physicalCurvature_nonneg ha hA hc hS hd'
  have hcurv := chain_sample_curvature hr D hD ⟨ha,hA,hc,hM,hC⟩ href hSparse i hp.1
    o u hrad hs₀ hsize htail hlevels
  have hcentre : (0 : E2) ∈ joinContDisk (rad+1) := by
    change dist (0 : E2) 0 ≤ rad+1
    rw [dist_self]
    linarith
  have hval l (hl : l < k) := chain_sample_values hr D hD i o u v hp hrad hwin₀ hsize hbig
    hl (hlevels l hl.le).1 (by simpa only [meshSpacing_rpow hL₀] using hnodes l hl)
  have hcont := Q.continuum hL hrad (hF d (by dsimp [d]; positivity)) (hF 9 (by norm_num))
    (hB := (by dsimp [B']; positivity : 0 ≤ B')) hj hjk hbig
    (fun l h₁ hk p hP => hcurv l h₁ hk 0 hcentre p d (hP.trans (by dsimp [d]; linarith)) le_rfl)
    (fun l h₁ hk z hz p hP => hcurv l h₁ hk z hz p 9 hP (by linarith)) hval
  refine ⟨?_, ?_, hcont⟩
  · intro l hl e he
    let := (r.schedule H β R).levelNeZero hs false (depthLevel i l)
    apply (hlevels l hl).1 e
    exact DelPairedReverse.ball_mono (interior_radius hL₀
      ((stencil_radius hL.le (by positivity : 0 ≤ 100*(rad+10))).trans
        (by linarith only [hwin₀, hrad]))) he
  · exact hcurv j hj hjk 0 hcentre _ d (stencil_radius hL.le (by positivity)) le_rfl

end SigmaModel.DelRefinementEstimates
