module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S7.BoundsAtEveryField
import Phi44.Proofs.S7b.Adm.Calculus
import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Existence of the observation-chain links

The matrices of paper lines 3858–3863 give the family required by
the transfer estimate at line 5256. The block observation adds a
quadratic to the energy of the conditional law.
-/

open Matrix Finset Filter
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs.TwoGrad

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem ordFive_square_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (a : ℝ) (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun z => 1 / 2 * (L z - a) ^ 2) x v = L (v 0) * L (v 1) := by
  let G (z : E) := 1 / 2 * (L z - a) ^ 2
  have hD (z : E) : HasFDerivAt G ((L z - a) • L) z := by
    have h := (((L.hasFDerivAt (x := z)).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext w
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ G) x (v 0) (v 1) = _
  rw [show fderiv ℝ G = (fun z => (L z - a) • L) from funext fun z => (hD z).fderiv]
  have h : HasFDerivAt (fun z => (L z - a) • L) (L.smulRight L) x :=
    (L.hasFDerivAt.sub_const a).smul_const L
  rw [h.fderiv]
  rw [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]

/-- The conditional potential has Hessian `V'' + TᵀT`. -/
private theorem ordFive_potential_hessian {V : TorusField (b * N) → ℝ}
    (hV : ContDiff ℝ ∞ V) (p : TorusField N) :
    ContDiff ℝ ∞ (conditionalPotential b V p) ∧
      ∀ x, hessian (conditionalPotential b V p) x = hessian V x + (blockAvg b N)ᵀ * blockAvg b N := by
  let T := blockAvg b N
  let L (y : TorusSite N) : TorusField (b * N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp T.mulVecLin.toContinuousLinearMap
  have hL (y : TorusSite N) (z : TorusField (b * N)) : L y z = (T *ᵥ z) y := rfl
  let Q (y : TorusSite N) (z : TorusField (b * N)) := 1 / 2 * (L y z - p y) ^ 2
  have hQ (y : TorusSite N) : ContDiff ℝ ∞ (Q y) := by
    have hl : ContDiff ℝ ∞ (fun z => L y z - p y) := (L y).contDiff.sub contDiff_const
    exact (hl.pow 2).const_smul (1 / 2 : ℝ)
  have hp : conditionalPotential b V p = fun z => V z + ∑ y, Q y z := by
    funext z
    simp only [conditionalPotential, Finset.mul_sum, Q, hL, T]
  rw [hp]
  have hsum : ContDiff ℝ ∞ (fun z => ∑ y, Q y z) := ContDiff.sum fun y _ => hQ y
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  refine ⟨hV.add hsum, fun x => ?_⟩
  ext i j
  simp only [hessian, Matrix.of_apply, derivEntry, Matrix.add_apply]
  rw [fun_iteratedFDeriv_add_apply (hV.of_le htwo).contDiffAt (hsum.of_le htwo).contDiffAt, _root_.add_apply,
    iteratedFDeriv_fun_sum_apply (fun y _ => ((hQ y).of_le htwo).contDiffAt), _root_.sum_apply]
  congr 1
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  change iteratedFDeriv ℝ 2 (fun z => 1 / 2 * (L y z - p y) ^ 2) x _ = _
  rw [ordFive_square_entry]
  simp only [hL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.transpose_apply, T]


private theorem boundedHigherDerivs_add {X : Type*} [Fintype X] [DecidableEq X]
    {V W : (X → ℝ) → ℝ} (hV : HasBoundedHigherDerivs V) (hW : HasBoundedHigherDerivs W) :
    HasBoundedHigherDerivs (fun x => V x + W x) := by
  refine ⟨hV.contDiff.add hW.contDiff, ?_⟩
  intro n hn
  obtain ⟨CV, hCV⟩ := hV.bounded n hn
  obtain ⟨CW, hCW⟩ := hW.bounded n hn
  refine ⟨CV + CW, fun x => ?_⟩
  have he : iteratedFDeriv ℝ n (fun x => V x + W x) x =
      iteratedFDeriv ℝ n V x + iteratedFDeriv ℝ n W x := by
    exact fun_iteratedFDeriv_add_apply (hV.contDiff.of_le (by simp)).contDiffAt
      (hW.contDiff.of_le (by simp)).contDiffAt
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hCV x) (hCW x))

private theorem boundedHigherDerivs_square {X : Type*} [Fintype X] [DecidableEq X]
    (L : (X → ℝ) →L[ℝ] ℝ) (a : ℝ) :
    HasBoundedHigherDerivs (fun x => 1 / 2 * (L x - a) ^ 2) := by
  let G (x : X → ℝ) : ℝ := 1 / 2 * (L x - a) ^ 2
  refine ⟨((L.contDiff.sub contDiff_const).pow 2).const_smul (1 / 2 : ℝ), ?_⟩
  have hD (x : X → ℝ) : HasFDerivAt G ((L x - a) • L) x := by
    have h := (((L.hasFDerivAt (x := x)).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext w
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  have hDD : fderiv ℝ (fderiv ℝ G) = fun _ => L.smulRight L := by
    funext x
    rw [show fderiv ℝ G = (fun z => (L z - a) • L) from funext fun z => (hD z).fderiv]
    exact ((L.hasFDerivAt.sub_const a).smul_const L).fderiv
  intro n hn
  refine ⟨‖L.smulRight L‖, fun x => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv (n := m + 1), ← norm_iteratedFDeriv_fderiv (n := m), hDD]
  cases m with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ m =>
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg (L.smulRight L)

private theorem boundedHigherDerivs_finset_sum {X ι : Type*} [Fintype X] [DecidableEq X]
    (s : Finset ι) (V : ι → (X → ℝ) → ℝ) (hV : ∀ i ∈ s, HasBoundedHigherDerivs (V i)) :
    HasBoundedHigherDerivs (fun x => ∑ i ∈ s, V i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show HasBoundedHigherDerivs (fun _ : X → ℝ => (0 : ℝ)) from
        ⟨contDiff_const, fun n hn => ⟨0, fun x => by
          simp [iteratedFDeriv_const_of_ne (show n ≠ 0 by omega)]⟩⟩)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact boundedHigherDerivs_add (hV _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hV _ (Finset.mem_insert_of_mem hi))

private theorem conditional_boundedHigherDerivs {H : TorusField (b * N) → ℝ}
    (hH : IsRegularEnergy H) (p : TorusField N) :
    HasBoundedHigherDerivs (conditionalPotential b H p) := by
  let L (y : TorusSite N) : TorusField (b * N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp (blockAvg b N).mulVecLin.toContinuousLinearMap
  have he : conditionalPotential b H p = fun x =>
      H x + ∑ y, 1 / 2 * (L y x - p y) ^ 2 := by
    funext x
    rw [conditionalPotential, Finset.mul_sum]
    rfl
  rw [he]
  exact boundedHigherDerivs_add ⟨hH.1, hH.2.2.2⟩
    (boundedHigherDerivs_finset_sum _ _ fun y _ => boundedHigherDerivs_square (L y) (p y))

private theorem castField_cancel {A B : ℕ} (h : A = B) (x : TorusField B) :
    castField h (castField h.symm x) = x := by cases h; rfl

private theorem castSite_cancel {A B : ℕ} (h : A = B) (x : TorusSite B) :
    castSite h (castSite h.symm x) = x := by cases h; rfl

/-- Assemble the link family from a positive Hessian bound for each step. -/
public theorem linkFamily_of_step_hessian (hT : TransferMatrix.ExistsUnique.Stmt)
    (hW : SpinPotential.Regular.Stmt) (C : ObservationChain)
    (hg : 0 < C.g) (hm : 0 < 64 + C.mass)
    (hreg : ∀ j (hj : j < C.M), IsRegularEnergy (C.stepEnergy j hj))
    (hco : ∀ j (hj : j < C.M), ∃ c > (0 : ℝ), ∀ p,
      HessianGE c (conditionalPotential C.b (C.stepEnergy j hj) p)) :
    ∃ J : C.LinkFamily, C.IsLinkFamily J := by
  classical
  obtain ⟨spinJ, hSpin, _⟩ := SpinLink.ExistsUnique.of_transferMatrix hT hW (C.side 0) C.mass C.g hg hm
  have hStep (j : ℕ) (hj : j < C.M) :
      ∃ J, IsLink C.b (C.stepEnergy j hj) J := by
    obtain ⟨c, hc, hcoerc⟩ := hco j hj
    have hExist (p : TorusField (C.side (j + 1))) :
        ∃ J, IsTransfer C.b (C.stepEnergy j hj) p J :=
      (hT _ _ _ c hc ((conditional_boundedHigherDerivs (hreg j hj) p).hasPolyHigherDerivs)
        (hcoerc p) (blockAvg C.b (C.side (j + 1)))ᵀ).2.exists
    exact ⟨fun p => (hExist p).choose, fun p => (hExist p).choose_spec⟩
  let J : C.LinkFamily
    | 0 => spinJ
    | j + 1 => fun p x => if hj : j < C.M then
        Matrix.of fun u y => (hStep j hj).choose p (castField (C.side_step j hj) x)
          (castSite (C.side_step j hj) u) y
      else 0
  refine ⟨J, hSpin, fun j hj => ?_⟩
  have hEq : (fun (p : TorusField (C.side (j + 1))) x => Matrix.of fun u y =>
      J (j + 1) p (castField (C.side_step j hj).symm x) (castSite (C.side_step j hj).symm u) y) =
      (hStep j hj).choose := by
    funext p x u y
    simp only [J, dite_eq_left hj, of_apply]
    exact congrArg₂ (fun f a => (hStep j hj).choose p f a y)
      (castField_cancel (C.side_step j hj) x) (castSite_cancel (C.side_step j hj) u)
  exact (congrArg (IsLink C.b (C.stepEnergy j hj)) hEq).mpr (hStep j hj).choose_spec

private theorem tuned_spin_mass {D : TunedSetup} (hθ : 0 < D.θ) (hθ' : D.θ ≤ 1) (g : ℝ)
    (hg : 0 < g) (hg' : g < 1 / (1 + |D.Cbar|)) (T : TunedFlow D g) (M : ℕ) (hM : 1 ≤ M) :
    0 < 64 + T.lam M := by
  have hband := (T.isTunedMass M hM).1.1
  have hbound : |D.Cbar| * g ≤ 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 1 + |D.Cbar|)).mp hg'
    nlinarith only [hh, hg]
  have hC := mul_le_mul_of_nonneg_right (le_abs_self D.Cbar) hg.le
  have ht : 0 ≤ schedAt D.b M D.θ 0 := by unfold schedAt; positivity
  have htl : schedAt D.b M D.θ 0 ≤ 1 := by
    have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
    have he : (2 * ((0 : ℤ) - M)) ≤ 0 := by omega
    exact (mul_le_of_le_one_right hθ.le (zpow_le_one_of_nonpos₀ hb he)).trans hθ'
  have hc : 0 ≤ bandCentre (schedAt D.b M D.θ 0) := by
    unfold bandCentre
    exact div_nonneg ht (by linarith only [htl])
  have ha := (abs_le.mp hband).1
  linarith only [ha, hbound, hC, hc]


private theorem hessianGE_of_screened {H : TorusField (b * N) → ℝ}
    (hH : IsRegularEnergy H) {c : ℝ} (hc : 0 < c)
    (hco : ∀ φ, FormLE
      (c • (-laplacian (b * N) + ((b : ℝ) ^ 2)⁻¹ •
        (1 : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)))
      (hessian H φ + (blockAvg b N)ᵀ * blockAvg b N)) (p : TorusField N) :
    HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b H p) := by
  obtain ⟨hs, he⟩ := ordFive_potential_hessian hH.1 p
  refine (adm_hessian_ge_iff hs _).mpr fun x f => ?_
  rw [he]
  have h := hco x f
  simp only [smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul] at h
  have hn : 0 ≤ f ⬝ᵥ (-laplacian (b * N) *ᵥ f) := coercive_laplacian_nonneg f
  rw [mul_assoc, ← show f ⬝ᵥ f = ∑ i, f i ^ 2 from by simp only [dotProduct, pow_two]]
  apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) hc.le).trans
  simpa only [add_mulVec, dotProduct_add] using h

private theorem regular_screened_of_transport {b N N' m : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (he : N = b * N') (cst : AdmConstants) {ε ν t a : ℝ} (H : TorusField N → ℝ)
    (hA : IsAdmissible cst b m N ε H)
    (hPert : ∀ x y, |hessian H 0 x y - (refCov b m N ν t)⁻¹ x y| ≤ a * env cst.ϱ' 1 ![x, y])
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ V : TorusField (b * N') → ℝ, IsAdmissible cst b m (b * N') ε V →
      (∀ x y, |hessian V 0 x y - (refCov b m (b * N') ν t)⁻¹ x y| ≤ a * env cst.ϱ' 1 ![x, y]) →
      ∀ φ, FormLE (c • (-laplacian (b * N') + ((b : ℝ) ^ 2)⁻¹ •
        (1 : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)))
        (hessian V φ + (blockAvg b N')ᵀ * blockAvg b N')) :
    IsRegularEnergy (transportEnergy he H) ∧
      ∀ p, HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b (transportEnergy he H) p) := by
  subst N
  exact ⟨hA.2.1, hessianGE_of_screened hA.2.1 hc (hco H hA hPert)⟩

private theorem hessian_lower_of_reference {L : ℕ} [NeZero L] {A : Matrix (TorusSite L) (TorusSite L) ℝ}
    {c t a : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hA : FormLE (c • (-laplacian L + t • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) -
      a • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) A) :
    FormLE ((-a) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) A := by
  intro f
  have hh := hA f
  have hLap : 0 ≤ f ⬝ᵥ (-laplacian L *ᵥ f) := coercive_laplacian_nonneg f
  have hp : 0 ≤ f ⬝ᵥ f := by simp only [dotProduct]; exact Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)
  have hpos := mul_nonneg hc (add_nonneg hLap (mul_nonneg ht hp))
  simp only [sub_mulVec, smul_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_add, smul_eq_mul] at hh ⊢
  linarith only [hh, hpos]

/-- At the tuned masses, the links exist and the level Hessians have
the lower and upper bounds required for the Bochner estimate (5178). -/
public theorem tuned_link_hessian (hT : TunedMass.Stmt) (hB : BoundsAtEveryField.Stmt)
    (hJ : TransferMatrix.ExistsUnique.Stmt) (hW : SpinPotential.Regular.Stmt) :
    TunedSetup.Eventually fun D => ∃ A > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
        let C := depthChain D.b D.Q M (T.lam M) g
        (∃ J : C.LinkFamily, C.IsLinkFamily J) ∧
        ∀ j ≤ M,
          let H := flowEnergy D.b D.Q M (T.lam M) g j
          IsRegularEnergy H ∧
          (∀ φ, FormLE ((-(A * T.coup M j)) • (1 : Matrix (TorusSite (D.levSide M j))
            (TorusSite (D.levSide M j)) ℝ)) (hessian H φ)) ∧ ∀ φ x y, |hessian H φ x y| ≤ K := by
  obtain ⟨c, hc, hB⟩ := hB
  obtain ⟨ϱ, hϱT, hϱB⟩ := (hT.and hB).exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  obtain ⟨κ, hκT, hκB⟩ := (hϱT.and hϱB).exists
  obtain ⟨δ, hδT, hδB⟩ := (hκT.and hκB).exists
  obtain ⟨Λ, hΛT, hΛB⟩ := (hδT.and hδB).exists
  obtain ⟨ϱ', ⟨hϱ'T, C, hC, hϱ'B⟩, hϱ'pos⟩ :=
    ((hΛT.and hΛB).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  filter_upwards [hϱ'T, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd, hϱ'B b hb3 hodd, Ioo_mem_nhdsGT zero_lt_one] with θ hθT hθB hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hΛ'T, hΛ'B⟩ := (hθT.and hθB).exists
  obtain ⟨ς, hςT, _, _, hAll, hςB⟩ := (hΛ'T.and hΛ'B).exists
  obtain ⟨K, hK⟩ := (hςT Q hratio).exists
  obtain ⟨_, _, C₁, hC₁, hCb⟩ := hK
  filter_upwards [hCb] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', bpos, Qpos⟩
  refine ⟨C * C₁, by positivity, C, hC, ?_⟩
  let g₀ := min (1 / (1 + |Cbar|)) (c * ((b : ℝ) ^ 2)⁻¹ / (2 * C * C₁))
  have hg₀ : 0 < g₀ := by dsimp [g₀]; positivity
  filter_upwards [hK', Ioo_mem_nhdsGT hg₀] with g hg hg'
  intro T M hM
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨α, β, hα, hβ, hU, hWin⟩ := (hg M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨ν, r', gm, hCoords⟩ := hU.exists_isFlowCoords
  have hwins := hWin ν r' gm hCoords
  let Ch := depthChain b Q M (T.lam M) g
  have hsteps (j : ℕ) (hj : j < M) :
      IsRegularEnergy (Ch.stepEnergy j hj) ∧ ∀ p,
        HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b (Ch.stepEnergy j hj) p) := by
    have hwin := (hwins.1 j hj.le).2.2.2 (T.lam M) ⟨hα, hβ⟩
    have hsize := hwins.2.2.2.2 j hj.le
    have hgm : 0 < gm j (T.lam M) := hwin.2.2.2.2.1
    have ha : 0 ≤ C₁ * gm j (T.lam M) := by positivity
    have hsmall : C * (C₁ * gm j (T.lam M)) ≤ c * ((b : ℝ) ^ 2)⁻¹ := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * C * C₁)).mp
        (hg'.2.trans_le (min_le_right ..))
      have hgmle := mul_le_mul_of_nonneg_left hwin.2.2.2.2.2.1 (show 0 ≤ C * C₁ by positivity)
      nlinarith only [h, hgmle]
    have hEven : Even (levelSide Q b M (j + 1)) := hratio.2.2.1.mul_right _
    have he : Ch.stepEnergy j hj = transportEnergy (levelSide_succ Q b M j hj)
        (flowEnergy b Q M (T.lam M) g j) := by
      funext φ
      change flowEnergy b Q M (T.lam M) g j (castField (levelSide_succ Q b M j hj).symm φ) = _
      have hh {n n' : ℕ} (h : n = n') (f : TorusField n → ℝ) (x : TorusField n') :
          f (castField h.symm x) = transportEnergy h f x := by subst n'; rfl
      exact hh _ _ _
    rw [he]
    exact regular_screened_of_transport (levelSide_succ Q b M j hj) _ _ hwin.2.1 hsize.2.1 hc
      (fun V had hpert => hςB (levelSide Q b M (j + 1)) hEven j _ V had (ν j (T.lam M))
        hsize.1.1 (s.sched j) hsize.1.2.1 (C₁ * gm j (T.lam M)) ha hpert hsmall)
  have hm := tuned_spin_mass (D := D) hθ.1 hθ.2.le g hg'.1
    (hg'.2.trans_le (min_le_left ..)) T M hM
  refine ⟨linkFamily_of_step_hessian hJ hW Ch hg'.1 hm
    (fun j hj => (hsteps j hj).1)
    (fun j hj => ⟨c * ((b : ℝ) ^ 2)⁻¹, by positivity, (hsteps j hj).2⟩), ?_⟩
  intro j hj
  obtain ⟨rem, hTCoords⟩ := T.isFlowCoords M hM
  have htc : IsCoords b j (levelSide Q b M j) θ (s.sched j)
      (flowEnergy b Q M (T.lam M) g j) (T.nu M j) (rem j (T.lam M)) (T.coup M j) := by
    simpa only [s, Stop.sched_eq, Stop.last] using
      hTCoords j hj (T.lam M) (Set.mem_singleton (T.lam M))
  have he : (ν j (T.lam M), r' j (T.lam M), gm j (T.lam M)) =
      (T.nu M j, rem j (T.lam M), T.coup M j) :=
    (hU j hj (T.lam M) ⟨hα, hβ⟩).unique (hCoords j hj (T.lam M) ⟨hα, hβ⟩) htc
  have hge : gm j (T.lam M) = T.coup M j := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
  have hwin := (hwins.1 j hj).2.2.2 (T.lam M) ⟨hα, hβ⟩
  have hsize := hwins.2.2.2.2 j hj
  have hEven : Even (levelSide Q b M j) := hratio.2.2.1.mul_right _
  have hφ := hAll (levelSide Q b M j) hEven j _ _ hwin.2.1
    (ν j (T.lam M)) hsize.1.1 (s.sched j) hsize.1.2.1 (C₁ * gm j (T.lam M))
    (mul_nonneg hC₁.le hwin.2.2.2.2.1.le) hsize.2.1
  refine ⟨hwin.2.1.2.1, ?_, ?_⟩
  · intro φ
    rw [← hge, mul_assoc]
    exact hessian_lower_of_reference hc.le hsize.1.2.1.1.le (hφ φ).1
  · intro φ x y
    have hϱ'₀ : 0 ≤ ϱ' := (show 0 < ϱ' from hϱ'pos).le
    have hx : Real.exp (-ϱ' * torusDist x y / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hd : 0 ≤ torusDist x y := Real.sqrt_nonneg _
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hϱ'₀) hd) (by norm_num))
    exact ((hφ φ).2.2.2.1 x y).trans ((mul_le_mul_of_nonneg_left hx hC.le).trans_eq (mul_one C))


/-- The family needed for (T1), (T2) and the chain rule in Step 1
exists uniformly at small bare coupling. -/
public theorem tuned_link_family (hT : TunedMass.Stmt) (hB : BoundsAtEveryField.Stmt)
    (hJ : TransferMatrix.ExistsUnique.Stmt) (hW : SpinPotential.Regular.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
        let C := depthChain D.b D.Q M (T.lam M) g
        ∃ J : C.LinkFamily, C.IsLinkFamily J := by
  apply MobilityAux.tunedEventually_mono _ (tuned_link_hessian hT hB hJ hW)
  intro D hD
  obtain ⟨_, _, _, _, hD⟩ := hD
  exact hD.mono fun _ h T M hM => (h T M hM).1

end Phi44.Proofs.TwoGrad
