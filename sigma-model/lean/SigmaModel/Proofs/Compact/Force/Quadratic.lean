module

public import SigmaModel.Proofs.Compact.Force.Graph
public import SigmaModel.Proofs.Compact.Force.Prediction

/-!
# Mixed quadratic cancellation (P2:L1035–1047)
-/

public section

open ContinuousLinearMap Filter
open scoped Matrix Topology

namespace SigmaModel.CompactForce

open Compact

noncomputable section

section MatrixEnergy

variable {X : Type*} [Fintype X] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] def ambientQuadratic (A : Matrix X X ℝ) (q : X → E) : ℝ :=
  (∑ x, ∑ y, A x y * inner ℝ (q x) (q y)) / 2

@[expose] def kernelAction {Y : Type*} (A : Matrix Y X ℝ) (q : X → E) (x : Y) : E :=
  ∑ y, A x y • q y

theorem ambientQuadratic_smooth (A : Matrix X X ℝ) :
    ContDiff ℝ 2 (ambientQuadratic (E := E) A) := by
  unfold ambientQuadratic
  apply ContDiff.div_const
  apply ContDiff.sum
  intro x _
  apply ContDiff.sum
  intro y _
  exact contDiff_const.mul ((proj (R := ℝ) (φ := fun _ : X => E) x).contDiff.inner ℝ
      (proj (R := ℝ) (φ := fun _ : X => E) y).contDiff)

theorem quadratic_first (A : Matrix X X ℝ) (hA : A.transpose = A)
    (q v : X → E) :
    fderiv ℝ (ambientQuadratic A) q v =
      ∑ x, ∑ y, A x y * inner ℝ (v x) (q y) := by
  have hs (x y : X) : A y x = A x y := congrFun (congrFun hA x) y
  have hp (x : X) : HasFDerivAt (fun q : X → E => q x)
      (proj (R := ℝ) (φ := fun _ : X => E) x) q :=
    (proj (R := ℝ) (φ := fun _ : X => E) x).hasFDerivAt
  have hd₁ (x y : X) := (hp x).inner ℝ (hp y)
  have hd₂ (x y : X) := (hd₁ x y).const_smul (A x y)
  have hd := HasFDerivAt.sum (fun x (_ : x ∈ Finset.univ) =>
    HasFDerivAt.sum (fun y (_ : y ∈ Finset.univ) => hd₂ x y))
  have hh := hd.const_smul (1 / 2 : ℝ)
  have hh' := hh.fderiv
  have he : ambientQuadratic (E := E) A =
      (1 / 2 : ℝ) • ∑ x, ∑ y, A x y • (fun q : X → E => inner ℝ (q x) (q y)) := by
    funext q
    simp [ambientQuadratic, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, hh']
  simp only [smul_apply, sum_apply, smul_eq_mul, comp_apply, fderivInnerCLM_apply,
    prod_apply, proj_apply]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => A x y * inner ℝ (q x) (v y))]
  simp_rw [hs, real_inner_comm (q _) (v _)]
  ring

theorem quadratic_second (A : Matrix X X ℝ) (hA : A.transpose = A)
    (q v w : X → E) :
    iteratedFDeriv ℝ 2 (ambientQuadratic A) q ![v,w] =
      ∑ x, ∑ y, A x y * inner ℝ (w x) (v y) := by
  rw [second_apply_eq (ambientQuadratic_smooth A).contDiffAt]
  simp_rw [quadratic_first A hA]
  have hp (y : X) : HasFDerivAt (fun q : X → E => q y)
      (proj (R := ℝ) (φ := fun _ : X => E) y) q :=
    (proj (R := ℝ) (φ := fun _ : X => E) y).hasFDerivAt
  have hd (x y : X) := ((hasFDerivAt_const (w x) q).inner ℝ (hp y)).const_smul (A x y)
  have hh := (HasFDerivAt.sum (fun x (_ : x ∈ Finset.univ) =>
    HasFDerivAt.sum (fun y (_ : y ∈ Finset.univ) => hd x y))).fderiv
  have he : (fun q : X → E => ∑ x, ∑ y, A x y * inner ℝ (w x) (q y)) =
      ∑ x, ∑ y, A x y • (fun q : X → E => inner ℝ (w x) (q y)) := by
    funext q
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, hh]
  simp [fderivInnerCLM_apply]

theorem quadratic_second_symm (A : Matrix X X ℝ) (hA : A.transpose = A)
    (q v w : X → E) :
    iteratedFDeriv ℝ 2 (ambientQuadratic A) q ![v,w] =
      ∑ x, ∑ y, A x y * inner ℝ (v x) (w y) := by
  rw [quadratic_second A hA, Finset.sum_comm]
  have hs (x y : X) : A y x = A x y := congrFun (congrFun hA x) y
  simp_rw [hs, real_inner_comm (w _) (v _)]

end MatrixEnergy

theorem precision_symmetric (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hK : K.transpose = K) : (g.A φ K).transpose = g.A φ K := by
  simp [Grid.A, Matrix.transpose_add, Matrix.transpose_mul, hK]

theorem prediction_equation {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hAP : g.A φ K * g.P φ K = (g.Q φ).transpose) (V : Config g.Y n) (x : g.X) :
    kernelAction (g.A φ K) (g.predict φ K V) x =
      ∑ Y, g.Q φ Y x • (V Y : Amb n) := by
  unfold kernelAction Grid.predict
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hAP, Matrix.transpose_apply]

theorem quadratic_observation_identity {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (K : Matrix g.X g.X ℝ) (hK : K.transpose = K)
    (hAP : g.A φ K * g.P φ K = (g.Q φ).transpose) (V : Config g.Y n)
    (q : g.X → Amb n) :
    ambientQuadratic K q + (∑ Y, ‖kernelAction (g.Q φ) q Y - (V Y : Amb n)‖ ^ 2 / 2) =
      ambientQuadratic (g.A φ K) (q - g.predict φ K V) +
        ((∑ Y, ‖(V Y : Amb n)‖ ^ 2 / 2) -
          ambientQuadratic (g.A φ K) (g.predict φ K V)) := by
  let A := g.A φ K
  let p := g.predict φ K V
  have hA := precision_symmetric g φ K hK
  have hs (x y : g.X) : A y x = A x y := congrFun (congrFun hA x) y
  have hcross : (∑ x, ∑ y, A x y * inner ℝ (p x) (q y)) =
      ∑ x, ∑ y, A x y * inner ℝ (q x) (p y) := by
    rw [Finset.sum_comm]
    simp_rw [hs, real_inner_comm (p _) (q _)]
  have hnormal : (∑ x, ∑ y, A x y * inner ℝ (q x) (p y)) =
      ∑ Y, inner ℝ (kernelAction (g.Q φ) q Y) (V Y : Amb n) := by
    calc
      _ = ∑ x, inner ℝ (q x) (kernelAction A p x) := by
        simp [kernelAction, inner_sum, real_inner_smul_right]
      _ = _ := by
        have hn (x : g.X) : kernelAction A p x = ∑ Y, g.Q φ Y x • (V Y : Amb n) :=
          prediction_equation g φ K hAP V x
        simp_rw [hn, inner_sum, real_inner_smul_right]
        rw [Finset.sum_comm]
        simp [kernelAction, sum_inner, real_inner_smul_left]
  have hgram : (∑ Y, ‖kernelAction (g.Q φ) q Y‖ ^ 2) =
      ∑ x, ∑ y, ((g.Q φ).transpose * g.Q φ) x y * inner ℝ (q x) (q y) := by
    simp_rw [← real_inner_self_eq_norm_sq, kernelAction, inner_sum, sum_inner,
      real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro Y _
    rw [Matrix.transpose_apply, real_inner_comm (q y) (q x)]
    ring
  have hshift : ambientQuadratic A (q - p) = ambientQuadratic A q +
      ambientQuadratic A p - (∑ x, ∑ y, A x y * inner ℝ (q x) (p y)) := by
    unfold ambientQuadratic
    simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hcross]
    ring
  change ambientQuadratic K q + _ = ambientQuadratic A (q - p) + _
  rw [hshift, hnormal]
  simp_rw [norm_sub_sq_real, ← Finset.sum_div] 
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hgram]
  have hsum : ambientQuadratic A q = ambientQuadratic K q +
      (∑ x, ∑ y, ((g.Q φ).transpose * g.Q φ) x y * inner ℝ (q x) (q y)) / 2 := by
    simp [A, ambientQuadratic, Grid.A, Matrix.add_apply, add_mul, Finset.sum_add_distrib, add_div]
  rw [hsum]
  ring

end
end SigmaModel.CompactForce
