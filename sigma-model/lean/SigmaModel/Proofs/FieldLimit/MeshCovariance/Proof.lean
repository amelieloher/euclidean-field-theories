module

public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Limits
public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Assembly
import all SigmaModel.Proofs.FieldLimit.MeshCovariance.Stopped
import all SigmaModel.Proofs.FieldLimit.MeshCovariance.MeshError

/-! # FieldMeshCovariance, L8205–L8234.

The conditional transition estimates and the separately stopped Riemann sums
identify the integrated bracket. The coordinate limits imply the fourth
Euclidean moment and the Hilbert–Schmidt discrepancy limits. -/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace SigmaModel

namespace FieldMeshCovarianceProof

noncomputable section

variable {n R d : ℕ} [NeZero R] {β θ T : ℝ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}

local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

omit [IsProbabilityMeasure P] in
private theorem coord_centered (hq : IsLangevin β R P q) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (G : ℝ × Ambient → Amb d) (τ : Fin d → ℝ) (m : ℕ) (k : Fin (m + 1)) (i : Fin d) :
    (fun o => fieldMeshCentered P T (fieldMeshFiltration q hq.measurable θ T hθ hT)
        (fieldStoppedTest θ τ G q) m k o i) =
      centered q P θ (τ i) (fun z => G z i) (fieldMeshTime T m k.val)
        (fieldMeshTime T m (k.val + 1)) := rfl

omit mΩ in
private theorem bracket_eq (G : ℝ × Ambient → Amb d) (τ : Fin d → ℝ)
    (a b : ℝ) (i j : Fin d) :
    (fun o => ∫ u in Set.Icc a b, if u ≤ min (τ i) (τ j) then
      2 * θ * ∑ x : Site R R, ∑ c : Fin n,
        fieldGradient (fun w => G (u, w) i) (q (clock θ u) o) (fun _ => (x, c)) *
        fieldGradient (fun w => G (u, w) j) (q (clock θ u) o) (fun _ => (x, c))
      else 0) =
      bracketIntegral (timedEnergy θ (fun z => G z i) (fun z => G z j) q)
        (min (τ i) (τ j)) a b := by
  funext o
  unfold bracketIntegral timedEnergy
  congr 1
  funext u
  rw [pairEnergy, rotationEnergy_pair]

private theorem mesh_covariance (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hq : IsLangevin β R P q)
    (G : ℝ × Ambient → Amb d) (τ : Fin d → ℝ)
    (hG : Smooth G) (hτ : ∀ i, τ i ∈ Set.Icc 0 T) :
    let F := fieldMeshFiltration q hq.measurable θ T hθ hT
    let X := fieldMeshCentered P T F (fieldStoppedTest θ τ G q)
    let Γ := fun (u : ℝ) (o : Ω) => Matrix.of fun (i j : Fin d) =>
      let v := q ((θ * u).toNNReal) o
      2 * θ * ∑ x : Site R R, ∑ a : Fin n,
        fieldGradient (fun w => G (u, w) i) v (fun _ => (x, a)) *
        fieldGradient (fun w => G (u, w) j) v (fun _ => (x, a))
    Tendsto (fun m => ∑ k, ∫⁻ o, ‖X m k o‖ₑ ^ 4 ∂P) atTop (𝓝 0) ∧
    Tendsto (fun m => ∑ k : Fin (m + 1), ∫⁻ o, ENNReal.ofReal (Bg.completionHS
      (Matrix.of (fun i j => condExp (F m k.val) P (fun x => X m k x i * X m k x j) o) -
        Matrix.of (fun i j => condExp (F m k.val) P (fun x =>
          ∫ u in Set.Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)),
            if u ≤ min (τ i) (τ j) then Γ u x i j else 0) o))) ∂P) atTop (𝓝 0) := by
  intro F X Γ
  have : IsProbabilityMeasure (torusLaw β R R n) :=
    isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
  obtain ⟨D⟩ := transitionData_nonempty (β := β) hn hR hβ
  let g (i : Fin d) := fun z : ℝ × Ambient => G z i
  have hg (i : Fin d) : Smooth (g i) :=
    (EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff.comp hG
  have hX (m : ℕ) (k : Fin (m + 1)) (i : Fin d) : (fun o => X m k o i) =
      centered q P θ (τ i) (g i) (fieldMeshTime T m k.val)
        (fieldMeshTime T m (k.val + 1)) := coord_centered hq hθ hT G τ m k i
  have hfour (i : Fin d) := scalar_fourth_limit D hq (g i) (hg i) hθ hT (hτ i)
  refine ⟨vector_fourth_limit X ?_ ?_, ?_⟩
  · intro m k i
    have hm : MemLp (fun o => X m k o i) 4 P := by
      rw [hX]
      exact centered_memLp hq (g i) (hg i) θ (τ i) _ _
    apply (hm.integrable_norm_pow' (p := 4)).congr
    exact .of_forall fun o => by
      change ‖X m k o i‖ ^ 4 = X m k o i ^ 4
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  · intro i
    convert hfour i using 1
    funext m
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (fun o => X m k o i ^ 4) =
        (fun o => centered q P θ (τ i) (g i) (fieldMeshTime T m k.val)
          (fieldMeshTime T m (k.val + 1)) o ^ 4) by
          exact congrArg (fun f : Ω → ℝ => fun o => f o ^ 4) (hX m k i)]
  let M (m : ℕ) (k : Fin (m + 1)) (o : Ω) :=
    Matrix.of (fun i j => condExp (F m k.val) P (fun x => X m k x i * X m k x j) o) -
      Matrix.of (fun i j => condExp (F m k.val) P (fun x =>
        ∫ u in Set.Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)),
          if u ≤ min (τ i) (τ j) then Γ u x i j else 0) o)
  apply matrix_error_limit M
  · intro m k i j
    exact (integrable_condExp.sub integrable_condExp).abs
  · intro i j
    have hlim := pair_covariance_limit D hq (g i) (g j) (hg i) (hg j) hθ hT (hτ i) (hτ j)
    convert hlim using 1
    funext m
    apply Finset.sum_congr rfl
    intro k _
    apply integral_congr_ae
    exact .of_forall fun o => by
      change |condExp (F m k.val) P (fun x => X m k x i * X m k x j) o -
        condExp (F m k.val) P (fun x =>
          ∫ u in Set.Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)),
            if u ≤ min (τ i) (τ j) then Γ u x i j else 0) o| = _
      have hprod := congrArg₂ (fun f g : Ω → ℝ => fun o => f o * g o)
        (hX m k i) (hX m k j)
      rw [hprod]
      have hb := bracket_eq (q := q) (θ := θ) G τ (fieldMeshTime T m k.val)
        (fieldMeshTime T m (k.val + 1)) i j
      change (fun x => ∫ u in Set.Icc (fieldMeshTime T m k.val)
        (fieldMeshTime T m (k.val + 1)), if u ≤ min (τ i) (τ j) then Γ u x i j else 0) =
        _ at hb
      rw [hb]
      rfl

end

end FieldMeshCovarianceProof

theorem FieldMeshCovariance.proof : FieldMeshCovariance.Stmt := by
  intro n R d _ hn hR β θ T hβ hθ hT Ω _ P _ q hq G τ hG hτ
  exact FieldMeshCovarianceProof.mesh_covariance hn hR hβ hθ hT hq G τ hG hτ

end SigmaModel
