module

public import SigmaModel.Statements.Drift.FiniteParts2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import SigmaModel.Proofs.Drift.MapFolding.TensorSlots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # DriftFiniteStability, L2467–L2484. Homogeneous polynomial jets on the pin. -/

public section

open Finset MvPolynomial

namespace SigmaModel.DriftFiniteStabilityAux

noncomputable section

private def HomJet {ι : Type} (m : ℕ) (f : ℝ → (ι → ℝ) → ℝ) : Prop :=
  (∀ z, ContDiffAt ℝ 2 (fun t => f t z) 0) ∧
    ∀ j ≤ 2, ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous m ∧
      ∀ z, iteratedDeriv j (fun t => f t z) 0 = p.eval z

private theorem homJet_term {ι : Type} {m : ℕ} (a : ℝ → ℝ)
    (ha : ContDiffAt ℝ 2 a 0) (p : MvPolynomial ι ℝ) (hp : p.IsHomogeneous m) :
    HomJet m (fun t z => a t * p.eval z) := by
  refine ⟨fun z => ha.mul contDiffAt_const, fun j _ => ?_⟩
  refine ⟨C (iteratedDeriv j a 0) * p, hp.C_mul _, fun z => ?_⟩
  rw [iteratedDeriv_mul_const_field, eval_mul, eval_C]

private theorem homJet_sum {ι κ : Type} {m : ℕ} (I : Finset κ)
    (f : κ → ℝ → (ι → ℝ) → ℝ) (hf : ∀ i ∈ I, HomJet m (f i)) :
    HomJet m (fun t z => ∑ i ∈ I, f i t z) := by
  classical
  refine ⟨fun z => ContDiffAt.sum (fun i hi => (hf i hi).1 z), fun j hj => ?_⟩
  have he (i : I) := (hf i i.2).2 j hj
  choose p hp hval using he
  refine ⟨∑ i : I, p i, IsHomogeneous.sum _ _ _ (fun i _ => hp i), fun z => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i hi => ((hf i hi).1 z).of_le (by exact_mod_cast hj)),
    map_sum]
  rw [← sum_attach I]
  exact sum_congr rfl fun i _ => hval i z

private def pinCoord {s d : ℕ} (x : Site s s) (i : Fin d) :
    MvPolynomial (DriftFinitePin s d) ℝ :=
  if h : x = 0 then 0 else X (⟨x, h⟩, i)

private theorem pinCoord_homogeneous {s d : ℕ} (x : Site s s) (i : Fin d) :
    (pinCoord x i).IsHomogeneous 1 := by
  unfold pinCoord
  split
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X ℝ _

private theorem pinCoord_eval {s d : ℕ} (x : Site s s) (i : Fin d)
    (z : DriftFinitePin s d → ℝ) :
    (pinCoord x i).eval z = driftFiniteUnpin z x i := by
  unfold pinCoord driftFiniteUnpin
  split <;> simp_all

private theorem quadratic_homJet {s d : ℕ} [NeZero s]
    (K : ℝ → Site s s → Site s s → ℝ)
    (hK : ∀ x y, ContDiffAt ℝ 2 (fun t => K t x y) 0) :
    HomJet 2 (fun t (z : DriftFinitePin s d → ℝ) =>
      driftFiniteQuadratic (Matrix.of (K t)) (driftFiniteUnpin z)) := by
  simp only [driftFiniteQuadratic, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Matrix.of_apply, Finset.mul_sum, Finset.sum_div]
  apply homJet_sum
  intro x _
  apply homJet_sum
  intro y _
  apply homJet_sum
  intro i _
  have he : (fun t (z : DriftFinitePin s d → ℝ) =>
      K t x y * (driftFiniteUnpin z y i * driftFiniteUnpin z x i) / 2) =
        fun t z => (K t x y / 2) * (pinCoord x i * pinCoord y i).eval z := by
    funext t z
    rw [eval_mul, pinCoord_eval, pinCoord_eval]
    ring
  rw [he]
  exact homJet_term _ ((hK x y).div_const 2) _
    ((pinCoord_homogeneous x i).mul (pinCoord_homogeneous y i))

private theorem tensor_homJet {s d m : ℕ} [NeZero s]
    (F : ℝ → DriftTensor d (Site s s) m)
    (hF : ∀ I w, ContDiffAt ℝ 2 (fun t => F t I w) 0)
    (hm : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, F t I w = A w) (a : ℝ) :
    HomJet m (fun t z => (F t).diag (driftFiniteUnpin z) / a) := by
  classical
  simp_rw [DriftMapFold.tensor_diag_eq_slot_sum _ _ (hm _), Finset.sum_div]
  apply homJet_sum
  intro I _
  apply homJet_sum
  intro k _
  let p := ∏ i : Fin m, pinCoord (I i) (k i)
  have hp : p.IsHomogeneous m := by
    simpa using IsHomogeneous.prod Finset.univ (fun i : Fin m => pinCoord (I i) (k i))
      (fun _ => 1) (fun i _ => pinCoord_homogeneous (I i) (k i))
  have he : (fun t (z : DriftFinitePin s d → ℝ) =>
      F t I (fun i => EuclideanSpace.single (k i) 1) *
        (∏ i, driftFiniteUnpin z (I i) (k i)) / a) =
        fun t z => (F t I (fun i => EuclideanSpace.single (k i) 1) / a) * p.eval z := by
    funext t z
    simp only [p, map_prod, pinCoord_eval]
    ring
  rw [he]
  exact homJet_term _ ((hF I _).div_const a) p hp

private def areaPoly {s d : ℕ} [NeZero s] (m : ℕ) : MvPolynomial (DriftFinitePin s d) ℝ :=
  ∑ x : Site s s, (∑ i : Fin d, pinCoord x i ^ 2) ^ m

private theorem areaPoly_homogeneous {s d : ℕ} [NeZero s] (m : ℕ) :
    (areaPoly (s := s) (d := d) m).IsHomogeneous (2 * m) := by
  apply IsHomogeneous.sum
  intro x _
  apply IsHomogeneous.pow
  exact IsHomogeneous.sum _ _ _ (fun i _ => (pinCoord_homogeneous x i).pow 2)

private theorem areaPoly_eval {s d : ℕ} [NeZero s] (m : ℕ) (z : DriftFinitePin s d → ℝ) :
    (areaPoly m).eval z = ∑ x, ‖driftFiniteUnpin z x‖ ^ (2 * m) := by
  simp only [areaPoly, map_sum, map_pow, pinCoord_eval, pow_mul,
    EuclideanSpace.real_norm_sq_eq]

theorem action_polynomial_jets {s d : ℕ} [NeZero s]
    (T : ℝ → DriftTensors d (Site s s))
    (hK : ∀ x y, ContDiffAt ℝ 2 (fun t => (T t).K x y) 0)
    (hF : ∀ I w, ContDiffAt ℝ 2 (fun t => (T t).F I w) 0)
    (hG : ∀ I w, ContDiffAt ℝ 2 (fun t => (T t).G I w) 0)
    (hmF : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, (T t).F I w = A w)
    (hmG : ∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, (T t).G I w = A w) :
    let k := fun t z => driftFiniteQuadratic (Matrix.of (T t).K) (driftFiniteUnpin z)
    let f := fun t z => (T t).F.diag (driftFiniteUnpin z) / 24
    let g := fun t z => (T t).G.diag (driftFiniteUnpin z) / 720
    let a := fun z => -(∑ x, ‖driftFiniteUnpin z x‖ ^ 2) / 2
    let b := fun z => -(∑ x, ‖driftFiniteUnpin z x‖ ^ 4) / 4
    (∀ z, ContDiffAt ℝ 2 (fun t => k t z) 0 ∧
      ContDiffAt ℝ 2 (fun t => f t z) 0 ∧ ContDiffAt ℝ 2 (fun t => g t z) 0) ∧
    ∃ U V Y : MvPolynomial (DriftFinitePin s d) ℝ,
      U.IsHomogeneous 2 ∧ V.IsHomogeneous 4 ∧
      (∀ z, U.eval z = deriv (fun t => k t z) 0 + a z) ∧
      (∀ z, V.eval z = f 0 z) ∧
      (∀ z, Y.eval z = iteratedDeriv 2 (fun t => k t z) 0 / 2 +
        deriv (fun t => f t z) 0 + g 0 z + b z) := by
  intro k f g a b
  have hk := quadratic_homJet (d := d) (fun t => (T t).K) hK
  have hf := tensor_homJet (fun t => (T t).F) hF hmF 24
  have hg := tensor_homJet (fun t => (T t).G) hG hmG 720
  change HomJet 2 k at hk
  change HomJet 4 f at hf
  change HomJet 6 g at hg
  obtain ⟨K₁, hK₁, eK₁⟩ := hk.2 1 (by decide)
  obtain ⟨K₂, _, eK₂⟩ := hk.2 2 (by decide)
  obtain ⟨F₀, hF₀, eF₀⟩ := hf.2 0 (by decide)
  obtain ⟨F₁, _, eF₁⟩ := hf.2 1 (by decide)
  obtain ⟨G₀, _, eG₀⟩ := hg.2 0 (by decide)
  refine ⟨fun z => ⟨hk.1 z, hf.1 z, hg.1 z⟩,
    K₁ + C (-1 / 2) * areaPoly 1, F₀,
    C (1 / 2) * K₂ + F₁ + G₀ + C (-1 / 4) * areaPoly 2,
    hK₁.add ((areaPoly_homogeneous 1).C_mul _), hF₀, ?_, ?_, ?_⟩
  · intro z
    rw [eval_add, eval_mul, eval_C, ← eK₁, iteratedDeriv_one, areaPoly_eval]
    dsimp [a]
    ring
  · intro z
    rw [← eF₀, iteratedDeriv_zero]
  · intro z
    simp only [eval_add, eval_mul, eval_C, ← eK₂, ← eF₁, ← eG₀, iteratedDeriv_one,
      iteratedDeriv_zero, areaPoly_eval]
    dsimp [b]
    ring

end

end SigmaModel.DriftFiniteStabilityAux

