module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixTermsRead

/-! The gathered finite matrix exponents are the short trace and tangent contractions
(L2040–L2055). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "R" => matrixBlocks X₀ Y
local notation "S" => StepOn.freeIn (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩)
  (StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z) (matrixBlocks X₀ Y)

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (hY : wide X₀.g Periods.plane X₀.M 21 {Y} ⊆ Periods.plane.ball X₀.M' Y)

include D h hY in
theorem site_origin_sum (f : Lattice → ℝ) :
    (∑ x : S, if (I).parent x = Y then f x else 0) = ∑' x, (I).siteWeight Y x • f x := by
  symm
  rw [tsum_eq_subtype_sum S _ (fun x hx => by
    have hn : (I).parent x ≠ Y := by
      intro hp
      exact hx ((matrix_domain Z D h x hp hY).region x (by
        rw [periods_dist_self]; positivity))
    simp [SigmaModel.FormalInput.siteWeight,hn])]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (I).parent x = Y <;> simp [SigmaModel.FormalInput.siteWeight,hx]

include hY in
/-- The generic gathered sum with the plane's concrete finite-set instances. -/
theorem matrix_gather_region (j : Fin 2) :
    (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).matExp st j.castSucc Y P) =
      ∑ x : S, if (I).parent x = Y then (X).matAt st R j x else 0 := by
  have h20 := (IntegralBase.wide_mono (X).g (X).T' (X).M (show (20:ℝ) ≤ 21 by norm_num)
    (Finset.Subset.refl _)).trans hY
  have hw : (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).matExp st j.castSucc Y P) =
      ∑ P ∈ (R).powerset, (X).matExp st j.castSucc Y P := by
    congr 1
    exact retained_filter_eq X₀ Y h20
  rw [hw]
  unfold StepOn.matExp
  have hj : j.castSucc ≠ (2:Fin 3) := by fin_cases j <;> decide
  simp only [hj,ite_false,Fin.val_castSucc]
  have hg := sum_walkSum_powerset X st (fun Q x => (X).matAt st Q j x) Y R
  refine hg.trans ?_
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (I).parent x = Y
  · have hx' : (X).T.blockOf (X).g (X).T' x = Y := hx
    simp only [hx,hx',ite_true]
  · have hx' : (X).T.blockOf (X).g (X).T' x ≠ Y := hx
    simp only [hx,hx',ite_false]

include D h hY in
theorem matrix_gather_zero :
    (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).matExp st 0 Y P) =
      ∑' x, (I).siteWeight Y x • ((1/2:ℝ) * FormalInput.pathCovRadial I
          (readLegs X₀ Y V (B := B) Z) x x X₀.eps -
        (X).b/2 * (FormalInput.tangentLow I (readLegs X₀ Y V (B := B) Z)
            (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
          FormalInput.tangentLow I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
              (readLegs X₀ Y V (B := B) Z)) x X₀.eps)) := by
  rw [← site_origin_sum Z D h hY]
  rw [show (0:Fin 3) = (0:Fin 2).castSucc from rfl,
    matrix_gather_region Z hY 0]
  apply Finset.sum_congr rfl
  intro x _
  change (if (I).parent x = Y then (X).matAt st R 0 x else 0) = _
  split_ifs with hx
  · exact (matrix_read_terms Z D h x hx hY).1
  · rfl

include D h hY in
theorem matrix_gather_one :
    (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).matExp st 1 Y P) =
      ∑' x, (I).siteWeight Y x • (-(1/4:ℝ) * FormalInput.traceHigh I
          (readLegs X₀ Y V (B := B) Z) x X₀.eps +
        (X).b/2 * (FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z)
            (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
          FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
              (readLegs X₀ Y V (B := B) Z)) x X₀.eps)) := by
  rw [← site_origin_sum Z D h hY]
  rw [show (1:Fin 3) = (1:Fin 2).castSucc from rfl,
    matrix_gather_region Z hY 1]
  apply Finset.sum_congr rfl
  intro x _
  change (if (I).parent x = Y then (X).matAt st R 1 x else 0) = _
  split_ifs with hx
  · exact (matrix_read_terms Z D h x hx hY).2
  · rfl

end SigmaModel.LowExpansionAux
