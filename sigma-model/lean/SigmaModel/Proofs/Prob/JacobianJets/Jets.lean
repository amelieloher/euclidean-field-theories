module

public import SigmaModel.Statements.Prob.Sphere
public import SigmaModel.Proofs.Prob.JacobianJets.JetTools
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# ProbSphereJacobianJets
P2:L2033: a fixed bound on the moving set and ten derivatives yields a bound on
nine derivatives of the absolute tangent determinant.
-/

public section

namespace SigmaModel.ProbJacobianJets

open LiftFlatScore

variable {I : Type*} [Fintype I] {n : ℕ}

private noncomputable def spinBasis :
    Module.Basis (Σ _ : I, Fin n) ℝ (I → Amb n) :=
  Pi.basis fun _ => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private theorem spinBasis_norm_le (j : Σ _ : I, Fin n) :
    ‖spinBasis j‖ ≤ 1 := by
  classical
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold spinBasis
  rw [Pi.basis_apply]
  by_cases hi : i = j.1
  · subst i
    rw [Pi.single_eq_same]
    exact ((EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one j.2).le
  · rw [Pi.single_eq_of_ne hi, norm_zero]
    exact zero_le_one

private theorem spinBasis_repr (v : I → Amb n) (i : Σ _ : I, Fin n) :
    (spinBasis.repr v) i = v i.1 i.2 := by
  unfold spinBasis
  rw [Pi.basis_repr]
  exact EuclideanSpace.basisFun_repr _ _ _ _

private noncomputable def jacMatrix (x r : I → Amb n)
    (L : (I → Amb n) →L[ℝ] (I → Amb n)) : Matrix (Σ _ : I, Fin n) (Σ _ : I, Fin n) ℝ :=
  fun i j => (L (fun k => Bg.spinProj (x k) (spinBasis j k)) +
      fun k => inner ℝ (x k) (spinBasis j k) • r k) i.1 i.2

private theorem jacMatrix_abs_det [DecidableEq I] (x r : I → Amb n)
    (L : (I → Amb n) →L[ℝ] (I → Amb n)) :
    probExtendedJacobian x r L = |(jacMatrix x r L).det| := by
  classical
  unfold probExtendedJacobian
  dsimp only
  rw [← LinearMap.det_toMatrix spinBasis]
  congr 1
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, spinBasis_repr]
  rfl

private theorem jet_coord {r : ℕ} {f : (I → Amb n) → I → Amb n}
    {x : I → Amb n} {A : ℝ} (h : JetAt r f x A) (i : I) :
    JetAt r (fun y => f y i) x A := by
  let p : (I → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj i
  have hp : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    change ‖v i‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using norm_le_pi_norm v i
  exact (h.map p).mono (by nlinarith [h.nonneg, norm_nonneg p])

private theorem jet_scalar_coord {r : ℕ} {f : (I → Amb n) → Amb n}
    {x : I → Amb n} {A : ℝ} (h : JetAt r f x A) (i : Fin n) :
    JetAt r (fun y => f y i) x A := by
  let p : Amb n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    change ‖v.ofLp i‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using PiLp.norm_apply_le v i
  exact (h.map p).mono (by nlinarith [h.nonneg, norm_nonneg p])

private theorem jet_projection {r : ℕ} {x v : I → Amb n}
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    JetAt r (fun y : I → Amb n => fun i => Bg.spinProj (y i) (v i)) x
      (1 + 2 ^ r * 2 ^ r) := by
  have hid : JetAt r (fun y : I → Amb n => y) x 1 := by
    apply (JetAt.linear (ContinuousLinearMap.id ℝ (I → Amb n)) x).mono
    rw [max_eq_left hx, mul_one]
    exact ContinuousLinearMap.norm_id_le
  apply jetAt_pi (by positivity)
  intro i
  have hi := jet_coord hid i
  have hc : JetAt r (fun _ : I → Amb n => v i) x 1 :=
    (JetAt.const r (v i) x).mono ((norm_le_pi_norm v i).trans hv)
  have h := hc.sub ((hi.inner hc).smul_fun hi)
  simpa only [Bg.spinProj, mul_one] using h

private theorem jet_normal {r : ℕ} {x v : I → Amb n}
    {F : (I → Amb n) → I → Amb n} {B : ℝ}
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hF : JetAt r F x B) :
    JetAt r (fun y : I → Amb n => fun i => inner ℝ (y i) (v i) • F y i) x
      (2 ^ r * 2 ^ r * B) := by
  have hid : JetAt r (fun y : I → Amb n => y) x 1 := by
    apply (JetAt.linear (ContinuousLinearMap.id ℝ (I → Amb n)) x).mono
    rw [max_eq_left hx, mul_one]
    exact ContinuousLinearMap.norm_id_le
  apply jetAt_pi (by positivity [hF.nonneg])
  intro i
  have hc : JetAt r (fun _ : I → Amb n => v i) x 1 :=
    (JetAt.const r (v i) x).mono ((norm_le_pi_norm v i).trans hv)
  simpa only [mul_one] using ((jet_coord hid i).inner hc).smul_fun (jet_coord hF i)

private theorem matrix_entry_jet {x : I → Amb n} {F : (I → Amb n) → I → Amb n}
    {B : ℝ} (hx : ‖x‖ ≤ 1) (hF : JetAt 10 F x B)
    (i j : Σ _ : I, Fin n) :
    JetAt 9 (fun y => jacMatrix y (F y) (fderiv ℝ F y) i j) x
      (2 ^ 9 * B * (1 + 2 ^ 9 * 2 ^ 9) + 2 ^ 9 * 2 ^ 9 * B) := by
  have hF9 : JetAt 9 F x B :=
    ⟨hF.smooth.of_le (by norm_num), fun k hk => hF.norm_le k (hk.trans (by omega))⟩
  have hd : JetAt 9 (fderiv ℝ F) x B := jetAt_fderiv hF
  have hp := jet_projection (r := 9) hx (spinBasis_norm_le j)
  have hn := jet_normal hx (spinBasis_norm_le j) hF9
  have ha := (jetAt_clm_apply hd hp).add hn
  exact jet_scalar_coord (jet_coord ha i.1) i.2

end SigmaModel.ProbJacobianJets

namespace SigmaModel

open LiftFlatScore ProbJacobianJets

theorem ProbSphereJacobianJets.proof : ProbSphereJacobianJets.Stmt := by
  intro N n B _h Bnonneg
  let D := N * n
  let A : ℝ := 2 ^ 9 * B * (1 + 2 ^ 9 * 2 ^ 9) + 2 ^ 9 * 2 ^ 9 * B
  refine ⟨(D.factorial : ℝ) * (max 1 (D : ℝ)) ^ 9 * (max 1 A) ^ D,
    by positivity, ?_⟩
  intro I _ hI F hs _ hF hpos
  dsimp only
  intro q
  classical
  let x := Bg.ambientConfig q
  have hx : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    change ‖(q i : Amb n)‖ ≤ 1
    have hn : ‖(q i : Amb n)‖ = 1 := by simp
    exact hn.le
  have hjet : JetAt 10 F x B := ⟨hs q, hF q⟩
  have hD : Fintype.card (Σ _ : I, Fin n) ≤ D := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact Nat.mul_le_mul_right n hI
  have hm := jetAt_det (r := 9) (D := D) hD
    (fun i j => matrix_entry_jet hx hjet i j)
  have hne : (jacMatrix x (F x) (fderiv ℝ F x)).det ≠ 0 := by
    have hp := hpos q
    rw [jacMatrix_abs_det] at hp
    exact abs_pos.mp hp
  have ha := jetAt_abs hm hne
  have he : (fun y => probExtendedJacobian y (F y) (fderiv ℝ F y)) =
      (fun y => |(jacMatrix y (F y) (fderiv ℝ F y)).det|) :=
    funext fun y => jacMatrix_abs_det y (F y) _
  rw [he]
  exact ⟨ha.smooth, ha.norm_le⟩

end SigmaModel
