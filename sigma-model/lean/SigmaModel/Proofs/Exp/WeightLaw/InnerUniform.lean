module

public import SigmaModel.Proofs.Exp.WeightLaw.InnerTests

/-! The law difference uniformly for the finite rotation orders (L7087–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical IntegralBase DensityTransferBound GaussianCoordinates Filter Bg MeasureTheory
open scoped Topology
local notation "PointJet" => LiftFlatScore.JetAt

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

omit [AddCommGroup G'] in
/-- A common bound for the operator norms of a family supported on a finite set. -/
theorem frozen_direction_bound {j : ℕ} (B : Finset G') (A : Fin j → G' → Skew n) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ i y v,
      ‖Matrix.toEuclideanLin (freezeDirections B A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u*‖v‖ := by
  classical
  let u := ∑ i : Fin j, ∑ y ∈ B, ‖ObsJets.matrixEnd n (A i y)‖
  have hu : 0 ≤ u := by dsimp [u]; positivity
  refine ⟨u,hu,?_⟩
  intro i y v
  by_cases hy : y ∈ B
  · have h₁ : ‖ObsJets.matrixEnd n (A i y)‖ ≤ ∑ z ∈ B, ‖ObsJets.matrixEnd n (A i z)‖ :=
      Finset.single_le_sum (f := fun z : G' => ‖ObsJets.matrixEnd n (A i z)‖)
        (fun _ _ => norm_nonneg _) hy
    have h₂ : (∑ z ∈ B, ‖ObsJets.matrixEnd n (A i z)‖) ≤ u :=
      Finset.single_le_sum (f := fun i : Fin j => ∑ y ∈ B, ‖ObsJets.matrixEnd n (A i y)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have h₃ := (ContinuousLinearMap.le_opNorm (ObsJets.matrixEnd n (A i y)) v).trans
      (mul_le_mul_of_nonneg_right (h₁.trans h₂) (norm_nonneg v))
    simpa only [ObsJets.matrixEnd_apply,freezeDirections,ite_eq_left hy] using h₃
  · simp [freezeDirections,hy,mul_nonneg hu]

/-- The estimate for the normalized directions, including the zero-order value. -/
theorem normalized_inner (X₀ : StepOn ℝ n G G') (C : Finset (StepLabel G G'))
    (K γ g₀ g₁ M : ℝ) (hK : 1 ≤ K) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hM : 0 ≤ M) :
    ∃ N : ℝ, 0 < N ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G')
      (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef),
      let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
        X.T,X.T',X.F,X.K⟩
      let B := X₀.selections.support C
      let m := StepOn.patternOf C
      let I := X₀.free B m
      SameGeometry X X₀ → InnerScales X g₀ g₁ → X.S.c₀ = Y.S.c₀ →
      ∀ e : ℝ, 0 ≤ e → e ≤ 1 → LawComparison X Y B m I K γ e → TestPackage X C M →
      ∀ (choice : G' → Option Lattice), (∀ y k, choice y = some k → k ∈ X.g.block) →
      ∀ (η : Config (X.fixed B m) n) (V : Config G' n), X.GoodOutput C V →
      ∀ j ≤ 8, ((∀ l ∈ C, l.outs = ∅) ∨ j = 0) →
      ∀ (A : Fin j → G' → Skew n),
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u'*‖v‖) →
      let f := fun z =>
        (∫ Z, X.integrand B C (rotateSpins A z V) choice
          (X.sample B m (rotateSpins A z V) η Z) ∂X.noise n B m) -
        (∫ Z, X.integrand B C (rotateSpins A z V) choice
          (Y.sample B m (rotateSpins A z V) η Z) ∂Y.noise n B m)
      ‖iteratedFDeriv ℝ j f 0 (fun i => Pi.single i 1)‖ ≤ N*e := by
  obtain ⟨J,hJ,hrot⟩ := rotation_bounds n 1 le_rfl
  choose N hN h using fun j : Fin 9 => inner_law_uniform X₀ C j.val K γ g₀ g₁ J M
    hK hγ hγ₁ hg₀ hg₁ (zero_le_one.trans hJ) hM
  let N₀ := ∑ j : Fin 9, (Nat.factorial 8 : ℝ)*N j
  have hN₀ : 0 < N₀ := Finset.sum_pos
    (fun j _ => mul_pos (by positivity) (hN j)) Finset.univ_nonempty
  refine ⟨N₀,hN₀,?_⟩
  intro 𝕜 _ X O' S' a' Y B m I hgeo hsc hc e he he' hLaw hTest choice hchoice η V hGood j hj
    hno A hA f
  have hB := selection_support_eq_of_scales X X₀ hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks C
  change X.selections.support C = B at hB
  obtain ⟨hDom,hBase⟩ := chart_package X C M hTest hsc.positive B hB I hLaw.free V hGood A
    (good_germ X C V hGood j A) hno choice hchoice η
  have hju : (j:ℝ)*X.u' ≤ 1 := by
    have hj' : (j:ℝ) ≤ 8 := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right hj' hsc.positive.le,hsc.rotation]
  obtain ⟨hv,hfr⟩ := hrot A X.u' hsc.positive.le hju hA V
  obtain ⟨_,hb⟩ := h ⟨j,by omega⟩ 𝕜 X O' S' a' hgeo hsc hc e he he' hLaw hTest choice
    hchoice V η A hGood hv hfr hDom (hBase hj hA)
  have hm := (iteratedFDeriv ℝ j f 0).le_opNorm (fun i => Pi.single i (1:ℝ))
  have hm' : ‖iteratedFDeriv ℝ j f 0 (fun i => Pi.single i 1)‖ ≤
      ‖iteratedFDeriv ℝ j f 0‖ := by simpa [Pi.norm_single] using hm
  refine hm'.trans ((ObsJets.norm_iterated_le_jet (r := 8) hj f 0).trans ?_)
  change jetNorm 8 f 0 ≤ N ⟨j,by omega⟩*e at hb
  calc
    _ ≤ (Nat.factorial j:ℝ)*(N ⟨j,by omega⟩*e) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ ((Nat.factorial 8:ℝ)*N ⟨j,by omega⟩)*e := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
        (mul_nonneg (hN ⟨j,by omega⟩).le he)
    _ ≤ N₀*e := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j : Fin 9 => (Nat.factorial 8:ℝ)*N j)
        (fun j _ => mul_nonneg (by positivity) (hN j).le)
        (Finset.mem_univ (⟨j,by omega⟩ : Fin 9))) he

end SigmaModel.WeightLaw

