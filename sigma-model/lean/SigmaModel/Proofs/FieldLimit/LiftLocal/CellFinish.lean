module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.CellSum
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import SigmaModel.Proofs.FieldLimit.CellResidual.Proof

/-! FieldLiftLocal, L8014–L8033: residual at the selected field scale. -/

public section

open MeasureTheory
open scoped Matrix ENNReal InnerProductSpace

namespace SigmaModel.FieldLiftLocalAux

open FormCalc FieldCellResidual MobResidualProof

variable {R n L : ℕ} [NeZero R] [NeZero L]

local notation "Ω" => Config (Site R R) n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

/-- A rotation supported on a cell, with the common exterior coefficient. -/
@[expose] noncomputable def cellRotation (Z : Finset (Site R R)) (u : Amb n)
    (V : Ω → Amb n) : Field :=
  fun q => rotArr (fun x => if x ∈ Z then (1 : ℝ) else 0)
    (fun _ => Matrix.vecMulVec u (V q) - Matrix.vecMulVec (V q) u) q

omit [NeZero R] in
theorem cellRotation_measurable (Z : Finset (Site R R)) (u : Amb n) (V : Ω → Amb n)
    (hV : Measurable V) : Measurable (cellRotation Z u V) := by
  apply Measurable.of_eval
  intro I
  have hq : Measurable (fun q : Ω => (q (I 0).1 : Amb n)) :=
    continuous_subtype_val.measurable.comp (measurable_pi_apply _)
  simp only [cellRotation,rotArr,oneArr,wedge_apply]
  have h1 : Measurable (fun q : Ω => inner ℝ (V q) (q (I 0).1 : Amb n)) :=
    hV.inner hq
  have h2 : Measurable (fun q : Ω => inner ℝ u (q (I 0).1 : Amb n)) :=
    measurable_const.inner hq
  have hv : Measurable (fun q : Ω => inner ℝ (V q) (q (I 0).1 : Amb n) • u -
      inner ℝ u (q (I 0).1 : Amb n) • V q) :=
    (h1.smul measurable_const).sub (h2.smul hV)
  exact measurable_const.mul ((PiLp.continuous_apply 2 _ (I 0).2).measurable.comp hv)

omit [NeZero R] in
theorem cellRotation_bounded (Z : Finset (Site R R)) (u : Amb n) (V : Ω → Amb n)
    (hu : ‖u‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) :
    ∀ q I, ‖cellRotation Z u V q I‖ ≤ 2 := by
  intro q I
  let x := (I 0).1
  let v : Amb n := q x
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (q x).property
  simp only [cellRotation,rotArr,oneArr,wedge_apply]
  split
  · rw [one_mul]
    change ‖(inner ℝ (V q) v • u - inner ℝ u v • V q) (I 0).2‖ ≤ 2
    refine (PiLp.norm_apply_le (inner ℝ (V q) v • u - inner ℝ u v • V q) _).trans
      ((norm_sub_le _ _).trans ?_)
    rw [norm_smul,norm_smul]
    have h1 : ‖inner ℝ (V q) v‖ ≤ 1 := by
      simpa [hv] using (norm_inner_le_norm (𝕜 := ℝ) (V q) v).trans
        (mul_le_mul_of_nonneg_right (hV q) (norm_nonneg v))
    have h2 : ‖inner ℝ u v‖ ≤ 1 := by
      simpa [hv] using (norm_inner_le_norm (𝕜 := ℝ) u v).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg v))
    nlinarith [mul_le_mul h1 hu (norm_nonneg u) zero_le_one,
      mul_le_mul h2 (hV q) (norm_nonneg (V q)) zero_le_one]
  · simp

omit [NeZero R] in
theorem cellRotation_support (Z : Finset (Site R R)) (u : Amb n) (V : Ω → Amb n) :
    ∀ q x, x ∉ Z → ∀ i, cellRotation Z u V q (fun _ => (x,i)) = 0 := by
  intro q x hx i
  simp [cellRotation,rotArr,oneArr,hx]

omit [NeZero R] in
theorem cellRotation_projection (β : ℝ) (Z : Finset (Site R R))
    (u : Amb n) (V : Ω → Amb n) (η : Ω) :
    pointProjection β Z (cellRotation Z u V) η =
      pointProjection β Z (fun q => rotArr (fun _ => (1 : ℝ))
        (fun _ => Matrix.vecMulVec u (V q)-Matrix.vecMulVec (V q) u) q) η := by
  unfold pointProjection boxCls
  congr 2
  funext q I
  simp [cellRotation, boxArr, rotArr, oneArr, (I 0).1.property]

/-- The normalized comparison summed over disjoint weighted cells. -/
theorem selected_cell_comparison (hn : 3 ≤ n) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L R : ℕ) [NeZero L] [NeZero R], ∀ (β : ℝ) (_hβ : 0 < β)
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ) (_hSk : 1 ≤ S k)
    (_hR : 3 ≤ R) (_hfit : 2*L^k ≤ R) (u : Amb n) (_hu : ‖u‖ = 1)
    (_hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    {I : Type} [Fintype I] (Q : Finset (Site R R)) (corn : I → Site R R)
    (_hZ : ∀ i, square (corn i) (L^k) ⊆ Q)
    (_hd : Pairwise fun i j => Disjoint (square (corn i) (L^k)) (square (corn j) (L^k)))
    (w : I → ℝ) (V : I → Config (Site R R) n → Amb n)
    (_hV : ∀ i, Measurable (V i)) (_hVunit : ∀ i q, ‖V i q‖ ≤ 1)
    (_hVext : ∀ i q q', Set.EqOn q q' (square (corn i) (L^k) : Set (Site R R))ᶜ →
      V i q = V i q')
    (D h₀ : ℝ) (_hD : 0 ≤ D) (_hh₀ : 0 < h₀)
    (_hdir : ∀ i, MobCostDirectionBounds (n := n) (L := L) ρ c β S k (corn i)
      (2*p) (D * S k ^ (-(1/3 : ℝ))))
    (_htrace : ∀ i, MobTraceEnvelope (n := n) β (S k) (corn i) (L^k) h₀
      (2*p) (D * S k ^ (-(1/3 : ℝ))))
    (_hgap : ∀ i, eLpNorm (fun q => V i q - mobRightDir (corn i) (L^k) q)
      (ENNReal.ofReal (2*p)) (torusLaw β R R n) ≤ ENNReal.ofReal (D / Real.sqrt (S k))),
    let t := (L : ℝ)^k * Real.sqrt (S k / β)
    let W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ :=
      fun q J => ∑ i, w i * cellRotation (square (corn i) (L^k)) u (V i) q J
    let G := fun q => ∑ i, w i *
      cellScalar (L := L) ρ c S k (corn i) u (cellRestrict (square (corn i) (L^k)) q)
    eLpNorm (fun η => ‖t⁻¹ • pointProjection β Q W η -
        t • boxCls β Q (fieldGradient G) η‖) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (C * (1+D) * S k ^ (-(1/6 : ℝ)) * Real.sqrt (∑ i, w i^2)) := by
  classical
  obtain ⟨C,hC,hres⟩ := FieldLiftCellResidual.proof n hn p hp
  refine ⟨C,hC,?_⟩
  intro L R _ _ β hβ ρ c S k hSk hR hfit u hu hy I _ Q corn hZ hd w V hV hVunit hVext
    D h₀ hD hh₀ hdir htrace hgap t W G
  let Z (i : I) := square (corn i) (L^k)
  let U (i : I) := cellRotation (Z i) u (V i)
  let F (i : I) := (cellScalar (L := L) ρ c S k (corn i) u) ∘ cellRestrict (Z i)
  have hF (i : I) : ContDiff ℝ (⊤ : ℕ∞) (F i) :=
    (cellScalar_smooth ρ c S k (corn i) u (by omega) hy).comp (cellRestrict (Z i)).contDiff
  have ht (i : I) : Real.sqrt (S k / β * (Z i).card) = t := by
    rw [show (Z i).card = (L^k)^2 from (SquareGeometry.proof R _ _ (by omega)).1]
    push_cast
    rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  let M := C*(1+D)*S k ^ (-(1/6 : ℝ))
  have hm (i : I) : eLpNorm (fun η => ‖t⁻¹ • pointProjection β (Z i) (U i) η -
      t • boxCls β (Z i) (fieldGradient (F i)) η‖) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal M := by
    have h := hres L R hR k hfit ρ c β S (corn i) h₀ D hβ hSk hh₀ hD
      (hdir i) (htrace i) u hu (V i) (hV i) (hVunit i) (hVext i) (hgap i)
    dsimp only at h
    change _ ≤ ENNReal.ofReal M
    simp_rw [show (fun η => pointProjection β (Z i) (U i) η) =
      fun η => pointProjection β (Z i) (fun q => rotArr (fun _ => (1 : ℝ))
        (fun _ => Matrix.vecMulVec u (V i q)-Matrix.vecMulVec (V i q) u) q) η from
      funext (cellRotation_projection β (Z i) u (V i))]
    have hb (η : Config (Site R R) n) : boxCls β (Z i) (fieldGradient (F i)) η =
        cls (condLaw β (Z i) η) (fun q I =>
          fderiv ℝ (fun v => inner ℝ u (mobBoxDirection (L := L) ρ c S k (corn i) v))
            (ambient q) (frame q (I 0))) := by
      unfold boxCls F
      rw [cellGradient_box _ _ ((cellScalar_smooth ρ c S k (corn i) u (by omega) hy).differentiable
        (by simp))]
      rfl
    simp_rw [hb]
    rw [← ht i]
    simpa [Z,M,gradArray,cellScalar] using h
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hs := weighted_gradient_residual (by omega : 0 < n) β p hβ hp.le Q Z hZ hd w U F
    hF t⁻¹ t (fun i => cellRotation_measurable _ _ _ (hV i))
    (fun i => ⟨2, cellRotation_bounded _ _ _ hu.le (hVunit i)⟩)
    (fun i => cellRotation_support _ _ _)
    (fun i q x hx j => cellGradient_support _ _
      ((cellScalar_smooth ρ c S k (corn i) u (by omega) hy).differentiable (by simp)) q x hx j)
    (fun _ => M) (fun i => ⟨hM,hm i⟩)
  refine hs.trans_eq ?_
  congr 1
  simp_rw [mul_comm (_^2) (M^2)]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM]

end SigmaModel.FieldLiftLocalAux
