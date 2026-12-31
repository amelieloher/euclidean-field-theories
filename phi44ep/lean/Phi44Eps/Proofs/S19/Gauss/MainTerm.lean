module

public import Phi44Eps.Proofs.S19.Gauss.Expansion
public import Phi44Eps.Proofs.S19.Gauss.SquareMeans
import Phi44Eps.Proofs.Foundations.MatrixResolvent.Main
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Phi44Eps.Proofs.S19.Gauss.Energy
import Phi44Eps.Proofs.S19.Gauss.Matrices
import Phi44Eps.Proofs.S19.Transport.Block

/-!
# The main term of `u'`

Paper `paper/phi44eps.tex`, lines 8322–8349 and 8364–8375. In `L²` of the law of `h_r` the vector `u'` is, up to a vector which is not random and an error `O(ε^{3/2} ρ⁻² ‖v‖_h)`, equal to `-𝒯(𝒬₂ v̄)`, with
`𝒯 f = f + (1-𝒮)(𝒮-𝓛)⁻¹ f`. The proof uses the bound `‖(𝒮-𝓛)⁻¹‖, ‖𝒯‖ ≤ 2/ρ` twice: for `v̄ - v' = (D/d_r)(𝒮-𝓛)⁻¹ 𝒬v'` and for the error `𝒬v' - 𝒬₂v̄`.
-/

public section

open Finset MeasureTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.GaussReduction

/-- A symmetric matrix with nonnegative entries and rows of at most one is a contraction of vectors in a Hilbert space. -/
private theorem sum_norm_sq_mulVec_le {Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Matrix Y Y ℝ} (h0 : ∀ x y, 0 ≤ K x y) (hs : ∀ x y, K x y = K y x) (h1 : ∀ x, ∑ y, K x y ≤ 1)
    (w : Y → E) : ∑ x, ‖∑ y, K x y • w y‖ ^ 2 ≤ ∑ y, ‖w y‖ ^ 2 := by
  have h2 (x : Y) : ‖∑ y, K x y • w y‖ ^ 2 ≤ ∑ y, K x y * ‖w y‖ ^ 2 := by
    have h3 : ‖∑ y, K x y • w y‖ ≤ ∑ y, K x y * ‖w y‖ := (norm_sum_le _ _).trans_eq (sum_congr rfl fun y _ => by rw [norm_smul, Real.norm_of_nonneg (h0 x y)])
    have h4 : (∑ y, K x y * ‖w y‖) ^ 2 ≤ (∑ y, K x y) * ∑ y, K x y * ‖w y‖ ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => h0 x y) (fun y _ => mul_nonneg (h0 x y) (sq_nonneg _)) fun y _ => by rw [mul_pow]; exact (by ring : K x y ^ 2 * ‖w y‖ ^ 2 = K x y * (K x y * ‖w y‖ ^ 2)).le
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (h4.trans (mul_le_of_le_one_left (sum_nonneg fun y _ => mul_nonneg (h0 x y) (sq_nonneg _)) (h1 x)))
  refine (sum_le_sum fun x _ => h2 x).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  simpa only [hs _ y] using h1 y

variable {B : UpperBlock} {C c : ℝ} {h : B.Fld} {J : B.Fld → B.Mat} {b : B.Mat}

/-- `(𝒮 - 𝓛)⁻¹` in `L²` of the law of the observation (e.upper.T). -/
theorem exists_resolvent (H : BlockBds C c B) (hb : bᵀ * b = B.D) (h : B.Fld) (f : TorusSite B.N → Lp ℝ 2 (B.obs h)) : ∃ w : TorusSite B.N → Lp ℝ 2 (B.obs h),
    (∀ w', IsShiftedResolvent b (B.obs h) B.S f w' ↔ w' = w) ∧
    (∀ x, IntegrableOn (fun t : ℝ => ∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (B.obs h) t (f y)) (Set.Ioi 0) ∧
      w x = ∫ t in Set.Ioi (0 : ℝ), ∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (B.obs h) t (f y)) ∧
    ∑ x, ‖w x‖ ^ 2 ≤ (B.ρ / 2)⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2 ∧ ∑ x, ‖f x + w x - ∑ y, B.S x y • w y‖ ^ 2 ≤ (B.ρ / 2)⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hB := H.contractive
  have hE := (Transport.isPerturbation hB h).energy
  have hdet : IsUnit b.det := by
    have h1 := Transport.isUnit_D hB
    rw [← hb, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  revert f
  rw [Transport.obs_eq hB h]
  exact siteMatrixResolvent (TorusSite B.N) (TorusSite B.N) b (Transport.blockEnergy B h) hdet hE.contDiff hE.isProbabilityMeasure B.S (B.ρ / 2) (half_pos H.rho_pos)
    (S_sub_posSemidef hB H.mass_le) (one_sub_S_posSemidef hB)

/-- The equation of `v'` (e.upper.vprime). -/
private theorem equation_v' [IsFiniteMeasure (B.obs h)] (H : BlockBds C c B) (hJ : B.IsTransport h J) (hb : bᵀ * b = B.D) (v : B.Fld) (x : TorusSite B.N) :
    (memLp_v' H hJ v x).toLp = diffusionResolvent b (B.obs h) 1
      (Lp.const 2 (B.obs h) ((B.S *ᵥ B.vbar v) x) + (memLp_v' H hJ v x).toLp - ∑ y, B.S x y • (memLp_v' H hJ v y).toLp - ∑ y, (B.d⁻¹ • B.D) x y • (memLp_Qv' H hJ v y).toLp) := by
  have hd := H.d_pos
  obtain ⟨h₁, h₂, h3⟩ := hJ.resolvent b hb v x
  have e1 : (memLp_v' H hJ v x).toLp = B.ρ • h₁.toLp := rfl
  have e2 : B.ρ • h₂.toLp = Lp.const 2 (B.obs h) ((B.S *ᵥ B.vbar v) x) + (memLp_v' H hJ v x).toLp - ∑ y, B.S x y • (memLp_v' H hJ v y).toLp - ∑ y, (B.d⁻¹ • B.D) x y • (memLp_Qv' H hJ v y).toLp := by
    have hs : B.S *ᵥ B.vbar v = B.ρ • v := by rw [UpperBlock.vbar, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ H.isUnit_S, Matrix.one_mulVec]
    have e3 (k : B.Fld) : B.ρ * (v x + ((B.D * B.G k * J k) *ᵥ v) x) = (B.S *ᵥ B.vbar v) x + B.v' J v k x - ∑ y, B.S x y * B.v' J v k y - ∑ y, (B.d⁻¹ • B.D) x y * (B.Q k *ᵥ B.v' J v k) y := by
      have e4 : B.ρ • (v + (B.D * B.G k * J k) *ᵥ v) = B.S *ᵥ B.vbar v + B.v' J v k - B.S *ᵥ B.v' J v k - (B.d⁻¹ • B.D) *ᵥ (B.Q k *ᵥ B.v' J v k) := by
        rw [hs, Matrix.mulVec_mulVec, UpperBlock.Q, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hd.ne', one_smul, Matrix.mul_sub, Matrix.sub_mulVec, UpperBlock.S, Matrix.sub_mulVec, Matrix.one_mulVec, smul_add,
          UpperBlock.v', Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        abel
      exact congrFun e4 x
    have m1 : MemLp (fun k => ∑ y, B.S x y * B.v' J v k y) 2 (B.obs h) := memLp_finsetSum _ fun y _ => (memLp_v' H hJ v y).const_mul _
    have m2 : MemLp (fun k => ∑ y, (B.d⁻¹ • B.D) x y * (B.Q k *ᵥ B.v' J v k) y) 2 (B.obs h) := memLp_finsetSum _ fun y _ => (memLp_Qv' H hJ v y).const_mul _
    have s1 : ∑ y, B.S x y • (memLp_v' H hJ v y).toLp = m1.toLp := by
      refine Lp.ext ?_
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      filter_upwards [m1.coeFn_toLp, ae_all_iff.2 fun y => (memLp_v' H hJ v y).coeFn_toLp, ae_all_iff.2 fun y => Lp.coeFn_smul (B.S x y) (memLp_v' H hJ v y).toLp] with k a1 a2 a3
      rw [a1, Finset.sum_apply]
      exact sum_congr rfl fun y _ => by rw [a3 y, Pi.smul_apply, a2 y, smul_eq_mul]
    have s2 : ∑ y, (B.d⁻¹ • B.D) x y • (memLp_Qv' H hJ v y).toLp = m2.toLp := by
      refine Lp.ext ?_
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      filter_upwards [m2.coeFn_toLp, ae_all_iff.2 fun y => (memLp_Qv' H hJ v y).coeFn_toLp, ae_all_iff.2 fun y => Lp.coeFn_smul ((B.d⁻¹ • B.D) x y) (memLp_Qv' H hJ v y).toLp] with k a1 a2 a3
      rw [a1, Finset.sum_apply]
      exact sum_congr rfl fun y _ => by rw [a3 y, Pi.smul_apply, a2 y, smul_eq_mul]
    rw [s1, s2]
    have mc : MemLp (fun _ : B.Fld => (B.S *ᵥ B.vbar v) x) 2 (B.obs h) := memLp_const _
    have s3 : Lp.const 2 (B.obs h) ((B.S *ᵥ B.vbar v) x) = mc.toLp := rfl
    rw [s3, ← MemLp.toLp_add, ← MemLp.toLp_sub, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ e3)
  rw [← e2, e1, h3, ← Semigroup.resolventCLM_apply, ← Semigroup.resolventCLM_apply, map_smul]

theorem u'_eq (B : UpperBlock) (J : B.Fld → B.Mat) (v k : B.Fld) (x : TorusSite B.N) : B.u' J v k x = ∑ y, (B.d • B.G 0) x y * B.v' J v k y - (B.Q k *ᵥ B.v' J v k) x := by
  have e : B.u' J v k = (B.d • B.G 0) *ᵥ B.v' J v k - B.Q k *ᵥ B.v' J v k := by
    rw [UpperBlock.u', UpperBlock.Q, ← Matrix.sub_mulVec, ← smul_sub, sub_sub_cancel, Matrix.smul_mulVec]
  exact congrFun e x

theorem memLp_u' (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) (x : TorusSite B.N) : MemLp (fun k => B.u' J v k x) 2 (B.obs h) := by
  simp only [u'_eq]
  exact (memLp_finsetSum _ fun y _ => (memLp_v' H hJ v y).const_mul _).sub (memLp_Qv' H hJ v x)

private theorem toLp_u' (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) (x : TorusSite B.N) :
    (memLp_u' H hJ v x).toLp = ∑ y, (B.d • B.G 0) x y • (memLp_v' H hJ v y).toLp - (memLp_Qv' H hJ v x).toLp := by
  refine Lp.ext ?_
  filter_upwards [(memLp_u' H hJ v x).coeFn_toLp, Lp.coeFn_sub (∑ y, (B.d • B.G 0) x y • (memLp_v' H hJ v y).toLp) (memLp_Qv' H hJ v x).toLp,
    Lp.coeFn_finsetSum univ fun y => (B.d • B.G 0) x y • (memLp_v' H hJ v y).toLp, (memLp_Qv' H hJ v x).coeFn_toLp, ae_all_iff.2 fun y => (memLp_v' H hJ v y).coeFn_toLp,
    ae_all_iff.2 fun y => Lp.coeFn_smul ((B.d • B.G 0) x y) (memLp_v' H hJ v y).toLp] with k a1 a2 a3 a4 a5 a6
  rw [a1, a2, Pi.sub_apply, a3, a4, Finset.sum_apply, u'_eq]
  congr 1
  exact sum_congr rfl fun y _ => by rw [a6 y, Pi.smul_apply, a5 y, smul_eq_mul]

/-- The constant of the main term. -/
@[expose] noncomputable def mainConst (C c : ℝ) : ℝ := 72 * C ^ 3 * (wtConst c * C) ^ 2

/-- **The main term of `u'`** (e.upper.uprime with the replacement of `𝒬v'` by `𝒬₂v̄`). -/
theorem main_term [IsFiniteMeasure (B.obs h)] (H : BlockBds C c B) (hJ : B.IsTransport h J) (hb : bᵀ * b = B.D) (v : B.Fld) : ∃ w : TorusSite B.N → Lp ℝ 2 (B.obs h),
    (∀ x, IntegrableOn (fun t : ℝ => ∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp) (Set.Ioi 0) ∧
      w x = ∫ t in Set.Ioi (0 : ℝ), ∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp) ∧
    ∑ x, ‖(memLp_u' H hJ v x).toLp - Lp.const 2 (B.obs h) (((B.d • B.G 0) *ᵥ B.vbar v) x) + ((memLp_quad_obs H h (qcoef B v x)).toLp + w x - ∑ y, B.S x y • w y)‖ ^ 2 ≤
      mainConst C c * (B.ε ^ 3 / B.ρ ^ 4) * B.normSq h v := by
  have hB := H.contractive
  have hd := H.d_pos
  have hρ := H.rho_pos
  have hε := H.eps_pos
  have hC := H.one_le_C
  have hac : B.obs h ≪ volume := by
    rw [Transport.obs_eq hB h]
    exact withDensity_absolutelyContinuous _ _
  let q : TorusSite B.N → Lp ℝ 2 (B.obs h) := fun x => (memLp_Qv' H hJ v x).toLp
  let f : TorusSite B.N → Lp ℝ 2 (B.obs h) := fun x => (memLp_quad_obs H h (qcoef B v x)).toLp
  let K : B.Mat := B.d⁻¹ • B.D
  have hKS : K * B.S = B.S * K := by rw [Matrix.smul_mul, Matrix.mul_smul, (isConv_D B).mul_comm (isConv_S B)]
  have hGK : (B.d • B.G 0) * K = 1 - B.S := by
    rw [one_sub_S, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hd.ne', one_smul, (isConv_G B).mul_comm (isConv_D B)]
  obtain ⟨w, hw, -, bw, -⟩ := exists_resolvent H hb h q
  obtain ⟨w₂, hw₂, iw₂, -, -⟩ := exists_resolvent H hb h f
  obtain ⟨wE, hwE, -, -, bE⟩ := exists_resolvent H hb h fun x => q x - f x
  have huniq : ∀ f w w' : TorusSite B.N → Lp ℝ 2 (B.obs h), IsShiftedResolvent b (B.obs h) B.S f w → IsShiftedResolvent b (B.obs h) B.S f w' → w = w' := fun f w w' h1 h2 => by
    obtain ⟨w₀, h0, -⟩ := exists_resolvent H hb h f
    rw [(h0 w).1 h1, (h0 w').1 h2]
  obtain ⟨hz, hu⟩ := expansion hac hKS hGK huniq (equation_v' H hJ hb v) ((hw w).2 rfl)
  -- the size of `v̄ - v'`
  have hN := normSq_nonneg h v
  have hN1 := normSq_vplus H h v
  set A := (wtConst c * C) ^ 2 with hA
  have hA0 : 0 ≤ A := sq_nonneg _
  have bq : ∑ x, ‖q x‖ ^ 2 ≤ C ^ 2 * A * B.ε ^ 2 * B.normSq h v := by
    refine (sum_norm_toLp_sq (memLp_Qv' H hJ v)).trans_le ((integral_Qv'_le H hJ v).trans ?_)
    calc C * B.ε ^ 2 * (C * B.normSq h (vplus B v)) ≤ C * B.ε ^ 2 * (C * (A * B.normSq h v)) := by gcongr
      _ = _ := by ring
  have ez (x : TorusSite B.N) : (memLp_vdiff H hJ v x).toLp = ∑ y, K x y • w y := by
    rw [← hz x]
    have mc : MemLp (fun _ : B.Fld => B.vbar v x) 2 (B.obs h) := memLp_const _
    exact MemLp.toLp_sub mc (memLp_v' H hJ v x)
  have bz : ∫ k, sqNorm (vdiff B J v k) ∂B.obs h ≤ 4 * C ^ 2 * A * B.ε ^ 2 / B.ρ ^ 2 * B.normSq h v := by
    rw [← sum_norm_toLp_sq (memLp_vdiff H hJ v)]
    simp only [ez]
    have h1 (x y : TorusSite B.N) : 0 ≤ K x y := mul_nonneg (inv_nonneg.2 hd.le) (Transport.D_nonneg hB x y)
    have h2 (x y : TorusSite B.N) : K x y = K y x := congrArg (B.d⁻¹ * ·) (congrFun (congrFun (Transport.D_transpose hB) y) x)
    have h3 (x : TorusSite B.N) : ∑ y, K x y ≤ 1 := by
      change ∑ y, B.d⁻¹ * B.D x y ≤ 1
      rw [← mul_sum, Transport.D_row_sum hB, mul_comm, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
      linarith
    refine (sum_norm_sq_mulVec_le h1 h2 h3 w).trans (bw.trans ((mul_le_mul_of_nonneg_left bq (sq_nonneg _)).trans_eq ?_))
    rw [inv_div, div_pow]
    ring
  -- the error
  have bEr : ∑ x, ‖q x - f x‖ ^ 2 ≤ 18 * C ^ 3 * A * B.ε ^ 3 / B.ρ ^ 2 * B.normSq h v := by
    have e (x : TorusSite B.N) : q x - f x = (((memLp_Qv' H hJ v x).sub (memLp_quad_obs H h (qcoef B v x))).toLp) := (MemLp.toLp_sub _ _).symm
    simp only [e]
    refine (sum_norm_toLp_sq (f := fun k => B.Q k *ᵥ B.v' J v k - fun x => quad (qcoef B v x) k) fun x => (memLp_Qv' H hJ v x).sub (memLp_quad_obs H h (qcoef B v x))).trans_le ?_
    have e1 (k : B.Fld) : (fun x => quad (qcoef B v x) k) = B.Q₂ k *ᵥ B.vbar v := funext fun x => (Q₂_mulVec B v k x).symm
    simp only [e1]
    refine (integral_error_le H hJ v bz).trans ?_
    have h1 : 1 ≤ C / B.ρ ^ 2 := (one_le_div (by positivity)).2 ((pow_le_one₀ hρ.le H.rho_le_one).trans hC)
    calc _ ≤ 2 * (C * B.ε * (4 * C ^ 2 * A * B.ε ^ 2 / B.ρ ^ 2 * B.normSq h v)) + 10 * C * B.ε ^ 3 * (C * (A * B.normSq h v)) * (C / B.ρ ^ 2) := by
          refine add_le_add_right ?_ _
          refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
          gcongr
      _ = _ := by ring
  have hw2 : IsShiftedResolvent b (B.obs h) B.S q fun x => w₂ x + wE x := by
    have h1 := ((hw₂ w₂).2 rfl).add ((hwE wE).2 rfl)
    simpa only [add_sub_cancel] using h1
  have hw3 : w = fun x => w₂ x + wE x := huniq q _ _ ((hw w).2 rfl) hw2
  refine ⟨w₂, iw₂, ?_⟩
  have key (x : TorusSite B.N) : (memLp_u' H hJ v x).toLp - Lp.const 2 (B.obs h) (((B.d • B.G 0) *ᵥ B.vbar v) x) + (f x + w₂ x - ∑ y, B.S x y • w₂ y) = -(q x - f x + wE x - ∑ y, B.S x y • wE y) := by
    rw [toLp_u' H hJ v x, hu x, hw3]
    simp only [smul_add, sum_add_distrib]
    abel
  calc _ = ∑ x, ‖q x - f x + wE x - ∑ y, B.S x y • wE y‖ ^ 2 := sum_congr rfl fun x _ => by rw [key x, norm_neg]
    _ ≤ (B.ρ / 2)⁻¹ ^ 2 * (18 * C ^ 3 * A * B.ε ^ 3 / B.ρ ^ 2 * B.normSq h v) := bE.trans (mul_le_mul_of_nonneg_left bEr (sq_nonneg _))
    _ = _ := by
        rw [mainConst, ← hA, inv_div, div_pow]
        ring

end Phi44Eps.Proofs.GaussReduction
