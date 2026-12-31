module

public import SigmaModel.Proofs.Exp.WeightFactor.UniformReadouts
public import SigmaModel.Proofs.Exp.WeightFactor.OptionalRatio
public import SigmaModel.Proofs.Exp.IntegralBase.Directions

/-! # Product and scalar cast for uniform factor jets (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {d : P → ℝ} {𝕜 : Type} [RCLike 𝕜]

theorem UniformJets.product {I : Type*} (S : Finset I) {f g : I → P → E → 𝕜}
    (h : ∀ i ∈ S, UniformJets r d (f i) (g i)) :
    UniformJets r d (fun p z => ∏ i ∈ S, f i p z) (fun p z => ∏ i ∈ S, g i p z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact UniformJets.of_common (B := 1) zero_le_one (fun _ => by
      simpa only [norm_one] using LiftFlatScore.JetAt.const r (1:𝕜) (0:E))
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).bilinear
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) (ContinuousLinearMap.mul ℝ 𝕜)

theorem UniformJets.cast {f g : P → E → ℝ} (h : UniformJets r d f g) :
    UniformJets r d (fun p z => (f p z : 𝕜)) (fun p z => (g p z : 𝕜)) := by
  obtain ⟨B,L,hB,hL,H⟩ := h
  refine ⟨B,L,hB,hL,fun p => ⟨cast_real_jet (H p).1,cast_real_jet (H p).2.1,?_⟩⟩
  simpa only [RCLike.ofReal_sub] using (cast_real_jet (𝕜 := 𝕜) (H p).2.2)

/-- A function on the zero-parameter rotation space has only its value jet. -/
theorem singleton_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin 0 → ℝ) → V) {B : ℝ} (hB : ‖f 0‖ ≤ B) : LiftFlatScore.JetAt 0 f 0 B := by
  have he : f = fun _ => f 0 := by
    funext z
    exact congrArg f (Subsingleton.elim z 0)
  rw [he]
  exact (LiftFlatScore.JetAt.const 0 _ 0).mono hB

/-- A mixed uniform rotation jet controls every multilinear entry on a finite chart. -/
theorem rotation_op_jet {G W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n j : ℕ} {u N : ℝ} {V : Config G n} {f : Config G n → W}
    (h : SigmaModel.JetAt r u f V N) (A : Fin j → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u*‖v‖)
    (hN : 0 ≤ N) :
    LiftFlatScore.JetAt r (fun z => f (rotateSpins A z V)) 0 (N*(max 1 (j:ℝ))^r) := by
  refine ⟨h.1 j A,fun k hk => (IntegralBase.jetAt_opNorm h A hA k hk).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hN
  exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hk)

end SigmaModel.WeightFactor
