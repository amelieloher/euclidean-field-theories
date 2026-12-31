module

public import SigmaModel.Proofs.Step.WindowRetained.CommonMatrixGather
public import SigmaModel.Proofs.Step.WindowRetained.Numerator
public import SigmaModel.Proofs.Step.LowExpansion.OriginSupports

/-! Matrix numerator at an arbitrary inner origin, LowWindowRetainedBound (L2040–L2055).
Adapts this repository's LowExpansion.MatrixNumerator. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {Y o₀ : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (hY : wide X₀.g Periods.plane X₀.M 21 {o₀} ⊆ Periods.plane.ball X₀.M' Y)

include D h hY in
theorem matrix_numerator_high (hb : 0 < X₀.b) :
    X₀.eps^2 * (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert o₀ P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).matExp st 1 o₀ P) =
      -(1/4:ℝ) * X₀.eps^2 * (∑' x, (I).siteWeight o₀ x • FormalInput.traceHigh I
          (readLegs X₀ Y V (B := B) Z) x X₀.eps) +
        (1/2:ℝ) * ∑' x, (I).siteWeight o₀ x •
          (FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathChart I
              (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
            FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
                (readLegs X₀ Y V (B := B) Z)) x X₀.eps) := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hS := site_weight_finite I hA.lawful rfl rfl o₀
  let S := hS.toFinset
  have hz (x : Lattice) (hx : x ∉ S) : (I).siteWeight o₀ x = 0 := by
    by_contra hn
    exact hx (Set.Finite.mem_toFinset hS |>.mpr hn)
  rw [matrix_gather_one Z D h hY,tsum_eq_sum (s := S) (fun x hx => by simp [hz x hx]),
    tsum_eq_sum (s := S) (fun x hx => by simp [hz x hx]),
    tsum_eq_sum (s := S) (fun x hx => by simp [hz x hx])]
  simp only [smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have he := WindowRetained.eps_sq_mul_strength X₀ hb
  rw [show (X).b = X₀.b from rfl]
  linear_combination ((I).siteWeight o₀ x / 2 *
    (FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathChart I
        (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
      FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
          (readLegs X₀ Y V (B := B) Z)) x X₀.eps))*he

include D h hY in
theorem matrix_numerator_total (hS : FiniteFieldStencils I) (hb : 0 < X₀.b) :
    X₀.eps^2 * ((∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert o₀ P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).matExp st 0 o₀ P) +
      (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert o₀ P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).matExp st 1 o₀ P)) =
      (1/2:ℝ) * (X₀.eps^2 * ∑' x, (I).siteWeight o₀ x • FormalInput.pathTrace I
          (readLegs X₀ Y V (B := B) Z) x X₀.eps) -
      (1/2:ℝ) * ∑' x, (I).siteWeight o₀ x •
        (FormalInput.pathTangent I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathChart I
            (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
          FormalInput.pathTangent I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
              (readLegs X₀ Y V (B := B) Z)) x X₀.eps) := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hS' := site_weight_finite I hA.lawful rfl rfl o₀
  let S := hS'.toFinset
  have hz (x : Lattice) (hx : x ∉ S) : (I).siteWeight o₀ x = 0 := by
    by_contra hn
    exact hx (Set.Finite.mem_toFinset hS' |>.mpr hn)
  rw [matrix_gather_zero Z D h hY,matrix_gather_one Z D h hY,
    tsum_eq_sum (s := S) (fun x hx => by simp [hz x hx]),
    tsum_eq_sum (s := S) (fun x hx => by simp [hz x hx]),
    tsum_eq_sum (s := S) (fun x hx => by simp [hz x hx]),
    tsum_eq_sum (s := S) (fun x hx => by simp [hz x hx])]
  simp only [smul_eq_mul,mul_add,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [FormalInput.tangent_split I (readLegs X₀ Y V (B := B) Z) X₀.eps hS
      (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)),
    FormalInput.tangent_split I (readLegs X₀ Y V (B := B) Z) X₀.eps hS (FormalInput.pathMean I
        (readLegs X₀ Y V (B := B) Z))]
  unfold FormalInput.pathTrace FormalInput.traceHigh
  have he := WindowRetained.eps_sq_mul_strength X₀ hb
  rw [show (X).b = X₀.b from rfl]
  simp only [smul_eq_mul]
  linear_combination ((I).siteWeight o₀ x / 2 *
    (FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathChart I
        (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
      FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
          (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
      FormalInput.tangentLow I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathChart I
          (readLegs X₀ Y V (B := B) Z)) x X₀.eps +
      FormalInput.tangentLow I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
          (readLegs X₀ Y V (B := B) Z)) x X₀.eps))*he

end SigmaModel.WindowRetained.CommonRead
