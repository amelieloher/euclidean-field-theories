module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkSetup
public import SigmaModel.Proofs.Exp.WeightFactor.WalkFamily

/-! # Fixed-index restricted walk inputs and their uniform budgets (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory
open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- All conclusions of the window and walk estimates on a fixed finite index set. -/
structure FixedWalkDomain (X : StepOn ℝ n G G') (s : StepState n G G')
    (S : Finset G) (D : ℝ) : Prop where
  cov : ∀ v ≥ 0, ‖readCV X s.B s.m S v‖ ≤ D/(1+v)
  defect : ∀ v ≥ 0, ‖readUV X s.B s.m S v‖ ≤ 1/4/(1+v)
  contraction : ‖readC X s.B s.m S*chordMat (readA X S) (fun i => X.parent s.V i)‖ ≤ 1/4
  corrected : ‖readC X s.B s.m S*chordMat (readH X s.B s.m S) (fun i => X.parent s.V i)‖ ≤ 1/4
  integral : ∀ x : S, ∀ k : ℕ, IntegrableOn
    (fun v => (readCV X s.B s.m S v*(-readUV X s.B s.m S v)^(k+1)) x x) (Set.Ioi 0)
  summable : ∀ x : S, Summable fun k : ℕ =>
    ∫ v in Set.Ioi (0:ℝ), (readCV X s.B s.m S v*(-readUV X s.B s.m S v)^(k+1)) x x

theorem RegionalWalk.fixed {X : StepOn ℝ n G G'} {s : StepState n G G'} {R : Finset G'}
    {S : Finset G} {D : ℝ} (h : RegionalWalk X s R D) (he : X.freeIn s R = S) :
    FixedWalkDomain X s S D := by
  subst S
  exact ⟨h.cov,h.defect,h.contraction,h.corrected,h.integral,h.summable⟩

namespace PairParameters

variable (p : PairParameters n G G')

theorem Data.corrected_bounds (d : p.Data) (S : Finset G)
    (hS : S ⊆ p.ref.free p.region p.marks) {V : Config G' n} {q : Config G n}
    {K D : ℝ} (hB : p.WalkBudget D K)
    (hX : FixedWalkDomain d.X ⟨p.region,p.marks,V,q⟩ S D)
    (hY : FixedWalkDomain d.Y ⟨p.region,p.marks,V,q⟩ S D) :
    ‖readH d.X p.region p.marks S‖ ≤ K ∧ ‖readH d.Y p.region p.marks S‖ ≤ K ∧
      ‖readH d.X p.region p.marks S-readH d.Y p.region p.marks S‖ ≤ K*(4*d.t) := by
  let B := p.freeCount*p.precK
  let e := (p.freeCount*p.precisionMod+p.windowMod)*(4*d.t)
  have hK : 0 ≤ p.precK := zero_le_one.trans p.precK_one
  have hN : 0 ≤ p.freeCount := by unfold freeCount; positivity
  have hP : 0 ≤ p.precisionMod := by
    have h := p.valid.B_pos
    unfold precisionMod; positivity
  have hW : 0 ≤ p.windowMod := by unfold windowMod; positivity
  have ht : 0 ≤ 4*d.t := mul_nonneg (by norm_num) d.nonneg
  have hcard : (S.card:ℝ) ≤ p.freeCount := by
    unfold freeCount
    exact_mod_cast Finset.card_le_card hS
  have hA : ‖readA d.X S‖ ≤ B := by
    refine (Bg.ChartEstimates.normMatrixOfEntryBound hK
      (A := readA d.X S) (fun i j => (d.precision_bounds (p := p) i j).1)).trans ?_
    rw [Fintype.card_coe]; exact mul_le_mul_of_nonneg_right hcard hK
  have hA' : ‖readA d.Y S‖ ≤ B := by
    refine (Bg.ChartEstimates.normMatrixOfEntryBound hK
      (A := readA d.Y S) (fun i j => (d.precision_bounds (p := p) i j).2.1)).trans ?_
    rw [Fintype.card_coe]; exact mul_le_mul_of_nonneg_right hcard hK
  have hAD : ‖readA d.X S-readA d.Y S‖ ≤ e := by
    refine (Bg.ChartEstimates.normMatrixOfEntryBound (mul_nonneg hP ht)
      (A := readA d.X S-readA d.Y S) (fun i j => (d.precision_bounds (p := p) i j).2.2)).trans ?_
    rw [Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hP ht)).trans ?_
    dsimp [e]; nlinarith only [mul_nonneg hW ht]
  have hU : ‖readU d.X p.region p.marks S‖ ≤ 1/4 := by
    change ‖readUV d.X p.region p.marks S 0‖ ≤ 1/4
    simpa only [add_zero,div_one] using hX.defect 0 le_rfl
  have hU' : ‖readU d.Y p.region p.marks S‖ ≤ 1/4 := by
    change ‖readUV d.Y p.region p.marks S 0‖ ≤ 1/4
    simpa only [add_zero,div_one] using hY.defect 0 le_rfl
  have hUD : ‖readU d.X p.region p.marks S-readU d.Y p.region p.marks S‖ ≤ e := by
    have H := (d.window_difference (p := p) S hS 0 le_rfl).2
    simp only [add_zero,div_one] at H
    refine H.trans ?_
    dsimp [e]; nlinarith only [mul_nonneg (mul_nonneg hN hP) ht]
  have H := corrected_difference (readA d.X S) (readA d.Y S)
    (readU d.X p.region p.marks S) (readU d.Y p.region p.marks S)
    (by dsimp [B]; positivity) (by dsimp [e]; positivity) hA hA' hAD hU hU' hUD
  have hB' : 2*B ≤ K := by dsimp [B]; linarith only [hB.matrix]
  refine ⟨H.1.trans hB',H.2.1.trans hB',H.2.2.trans ?_⟩
  calc
    _ = ((4*p.freeCount*p.precK+2)*(p.freeCount*p.precisionMod+p.windowMod))*(4*d.t) := by
      dsimp [B,e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB.matrixDiff ht

/-- Instantiate the residual chart for any retained block set with the walk domain bounds. -/
@[expose] noncomputable def Data.residualChart (d : p.Data) {K D : ℝ} (hK : p.Budget K)
    (hBudget : p.WalkBudget D K) (hD : 0 ≤ D) {j : ℕ} (R : Finset G')
    (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice)
    (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖)
    (hX : RegionalWalk d.X ⟨p.region,p.marks,V,q⟩ R D)
    (hY : RegionalWalk d.Y ⟨p.region,p.marks,V,q⟩ R D) :
    ResidualChart p.ref p.region p.marks (p.ref.free p.region p.marks ∩ p.ref.sites R)
      j K p.w p.u p.Kc p.Cl.A := by
  let S := p.ref.free p.region p.marks ∩ p.ref.sites R
  have hS : S ⊆ p.ref.free p.region p.marks := Finset.inter_subset_left
  have hx := hX.fixed (d.geometry.freeIn _ R)
  have hy := hY.fixed ((d.geometry' (p := p)).freeIn _ R)
  have hPM : 0 ≤ p.precisionMod := by
    have hB := p.valid.B_pos
    unfold precisionMod; positivity
  have hN : 0 ≤ p.freeCount := by unfold freeCount; positivity
  have hW : 0 ≤ p.windowMod := by unfold windowMod; positivity [p.precK_one]
  have ht : 0 ≤ 4*d.t := mul_nonneg (by norm_num) d.nonneg
  refine {
    toRegularChart := d.chart (p := p) hK V q choice A hA
    precision := fun x y => ?_
    corrected := d.corrected_bounds (p := p) S hS hBudget hx hy
    contraction := hx.contraction
    contraction' := hy.contraction
    correctedContraction := hx.corrected
    correctedContraction' := hy.corrected
    scalar := fun x => ?_ }
  · change |d.X.prec x y| ≤ K ∧ |d.Y.prec x y| ≤ K ∧
      |d.X.prec x y-d.Y.prec x y| ≤ K*(4*d.t)
    obtain ⟨h₁,h₂,h₃⟩ := d.precision_bounds (p := p) x y
    exact ⟨h₁.trans hK.covariance,h₂.trans hK.covariance,
      h₃.trans (mul_le_mul_of_nonneg_right hBudget.precMod ht)⟩
  · change |fixedScalar d.X p.region p.marks S x| ≤ K ∧
      |fixedScalar d.Y p.region p.marks S x| ≤ K ∧
      |fixedScalar d.X p.region p.marks S x-fixedScalar d.Y p.region p.marks S x| ≤ K*(4*d.t)
    refine ⟨(fixedScalar_abs _ _ _ _ x hD hx.cov hx.defect (hx.integral x)
      (hx.summable x)).trans hBudget.scalar,
      (fixedScalar_abs _ _ _ _ x hD hy.cov hy.defect (hy.integral x)
        (hy.summable x)).trans hBudget.scalar,?_⟩
    have H := fixedScalar_difference d.X d.Y p.region p.marks S x hD (mul_nonneg hW ht)
      hy.cov hx.defect hy.defect (fun v hv => (d.window_difference (p := p) S hS v hv).1)
      (fun v hv => (d.window_difference (p := p) S hS v hv).2) (hx.integral x) (hy.integral x)
      (hx.summable x) (hy.summable x)
    exact H.trans ((by ring : _ =
      (|((n:ℝ)-1)/2| * ((2+(D+1)*Real.pi)*p.windowMod))*(4*d.t)).trans_le
        (mul_le_mul_of_nonneg_right hBudget.scalarDiff ht))

end PairParameters
end SigmaModel.WeightFactor


