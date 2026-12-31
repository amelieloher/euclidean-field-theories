module

public import YMFlow.M456.Proofs.QuadApprox.Setup
public import YMFlow.M456.Proofs.QuadApprox.Core
public import YMFlow.M456.Proofs.QuadApprox.Eigen
public import YMFlow.M456.Proofs.QuadApprox.Pair
public import YMFlow.Lib.Torus.PF2
public import YMFlow.Lib.Misc.PF1
public import YMFlow.Lib.Resolvent.PF2

/-!
# l.quadapprox, helper: the core estimate (13:326-330)

With `u_a = K_m^a g` and `D = χ_j(X₀ + X₁)`:
`Σ_{m,m'} D_m D_{m'} ⟨u_{m₁}, C_m u_{m'₀}⟩⟨u_{m'₁}, C_m u_{m₀}⟩ ≤ C j⁻⁸` uniformly in `m` (`core_bound`).
`⟨u_a, C u_b⟩ = (2π)⁻⁴ ∫ F_{ab}` (`pairM_eq`), `F_{ab}(k) = Σ_i λ_i^{a+b} λ_i⁻¹ |v_i* ĝ(k)|²` at almost every `k`
(`quad_ev`, Lib `KGood.ff_iterate`), the pointwise bound `g_pt` with `λ_i ≤ ‖K_m‖ ≤ λ_*/2` (Lib `ae_eig_le`),
`λ_i ≥ c|h|²` where `v_i* ĝ ≠ 0` (Lib `eig_ge`, `ĝ ⊥ h`), `|ĝ|² ≤ |h|²`, then `iter_bound` and Lib
`integral_rho_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Polynomial

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow Lib.Resolvent Lib.Torus

/-- `u_a = K^a g`. -/
def uK (K : Kern) (a : ℕ) : Link ℤ → ℝ := (K.act (M := ℝ))^[a] g0

/-- `F_{ab}(k) = Re (K̂^a ĝ)* Ĉ (K̂^b ĝ)`, written with the transforms of `u_a, u_b`. -/
def Fab (K : Kern) (a b : ℕ) (k : Dir → ℝ) : ℝ :=
  (star (fourierField (uK K a) k) ⬝ᵥ (K.transInv k *ᵥ fourierField (uK K b) k)).re

theorem L1_g0 : L1 g0 := L1_curlTest _

theorem integrable_dot {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : ∀ i j, IntegrableOn (fun k => Y k i j) kbox)
    {x y : Link ℤ → ℝ} (hx : L1 x) (hy : L1 y) :
    Integrable (fun k => star (fourierField x k) ⬝ᵥ (Y k *ᵥ fourierField y k)) (volume.restrict kbox) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hc : Continuous fun k => star (fourierField x k i) * fourierField y k j :=
    ((continuous_ff hx i).star).mul (continuous_ff hy j)
  obtain ⟨B, hB⟩ := Lib.Misc.isCompact_kbox.exists_bound_of_continuousOn hc.continuousOn
  have h := (hY i j).bdd_mul (c := B) hc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun k hk => hB k hk)
  refine h.congr (Filter.Eventually.of_forall fun k => ?_)
  simp only
  ring

theorem two_op_le {p : BlockParams} (hlam : lamStarE p ≠ ⊤) (m : ℕ) :
    2 * (Kseq p m).opNormL2.toReal ≤ (lamStarE p).toReal := by
  have h : 2 * (Kseq p m).opNormL2 ≤ lamStarE p := by
    unfold lamStarE
    gcongr
    exact le_iSup (fun m => (Kseq p m).opNormL2) m
  have := ENNReal.toReal_mono hlam h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

variable {K : Kern} {c CK S : ℝ}

theorem Fab_eq (hKd : KData K c CK S) {k : Dir → ℝ} {G : Matrix Dir Dir ℂ}
    (H : PtHyp k (K.symbolK k) (K.transInv k) G c CK) (a b : ℕ) :
    Fab K a b k = ∑ i, H.herm.eigenvalues i ^ (a + b) * (H.herm.eigenvalues i)⁻¹ *
      ‖star (ev H.herm i) ⬝ᵥ fourierField g0 k‖ ^ 2 := by
  unfold Fab uK
  rw [hKd.good.ff_iterate L1_g0 k a, hKd.good.ff_iterate L1_g0 k b, quad_ev H, Complex.ofReal_re]

theorem pairM_uK (hKd : KData K c CK S) (a b : ℕ) :
    pairM (covKernel fun k => K.transInv k) (uK K a) (uK K b) =
      ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, Fab K a b k := by
  have hL : ∀ n, L1 (uK K n) := fun n => hKd.good.iterate_L1 L1_g0 n
  rw [pairM_eq hKd.integ (hL a) (hL b)]
  congr 1
  unfold Fab
  exact (integral_re (integrable_dot hKd.integ (hL a) (hL b))).symm

theorem integrable_Fab (hKd : KData K c CK S) (a b : ℕ) : Integrable (Fab K a b) (volume.restrict kbox) :=
  (integrable_dot hKd.integ (hKd.good.iterate_L1 L1_g0 a) (hKd.good.iterate_L1 L1_g0 b)).re

/-- The good momenta: the clauses of l.km hold and the eigenvalues are at most `‖K‖`. -/
theorem ae_good (hKd : KData K c CK S) :
    ∀ᵐ k ∂(volume.restrict kbox), k ∈ kbox ∧ k ≠ 0 ∧ ∀ v : Dir → ℂ, v ≠ 0 → ∀ μ : ℝ,
      K.symbolK k *ᵥ v = (μ : ℂ) • v → μ ≤ K.opNormL2.toReal := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, Lib.Misc.ae_ne_zero_kbox, ae_eig_le hKd.good hKd.op]
    with k h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The pointwise bound at two good momenta. -/
theorem pt_good (hKd : KData K c CK S) {L CP : ℝ} {j : ℕ} {P : ℝ[X]}
    (hP : ∀ t, 0 ≤ t → t ≤ L → |P.eval t| ≤ CP * ((1 + (j : ℝ) ^ 2 * t) ^ 3)⁻¹)
    (hL : 2 * K.opNormL2.toReal ≤ L) {k k' : Dir → ℝ}
    (hk : k ∈ kbox ∧ k ≠ 0 ∧ ∀ v : Dir → ℂ, v ≠ 0 → ∀ μ : ℝ,
      K.symbolK k *ᵥ v = (μ : ℂ) • v → μ ≤ K.opNormL2.toReal)
    (hk' : k' ∈ kbox ∧ k' ≠ 0 ∧ ∀ v : Dir → ℂ, v ≠ 0 → ∀ μ : ℝ,
      K.symbolK k' *ᵥ v = (μ : ℂ) • v → μ ≤ K.opNormL2.toReal) :
    ∑ mm ∈ (DP P).support ×ˢ (DP P).support, (DP P).coeff mm.1 * (DP P).coeff mm.2 *
        Fab K (mm.1 1) (mm.2 0) k * Fab K (mm.2 1) (mm.1 0) k' ≤
      CP ^ 2 * (c⁻¹) ^ 2 * Lib.Misc.rho ((j : ℝ) ^ 2 * c) k * Lib.Misc.rho ((j : ℝ) ^ 2 * c) k' := by
  obtain ⟨G, H⟩ := hKd.pt k hk.1 hk.2.1
  obtain ⟨G', H'⟩ := hKd.pt k' hk'.1 hk'.2.1
  simp_rw [Fab_eq hKd H, Fab_eq hKd H']
  have hc := hKd.c_pos
  have hA := mul_pos hc (Lib.Misc.hsq_pos hk.1 hk.2.1)
  have hA' := mul_pos hc (Lib.Misc.hsq_pos hk'.1 hk'.2.1)
  have key := g_pt (L := L) hP hc hA hA'
    (l := H.herm.eigenvalues) (w := fun i => ‖star (ev H.herm i) ⬝ᵥ fourierField g0 k‖ ^ 2)
    (l' := H'.herm.eigenvalues) (w' := fun i => ‖star (ev H'.herm i) ⬝ᵥ fourierField g0 k'‖ ^ 2)
    (fun i => le_trans (by linarith [hk.2.2 _ (ev_ne_zero H.herm i) _ (ev_eigen H.herm i)]) hL)
    (fun i => by positivity)
    (fun i hw => eig_lower H (dot_ff_curlTest (plaqJ 0) k) i fun h0 => hw (by rw [g0, h0]; simp))
    (by rw [sum_w]; exact mul_le_mul_of_nonneg_left (vsq_ff_curlTest_le (plaqJ 0) k) hc.le)
    (fun i => le_trans (by linarith [hk'.2.2 _ (ev_ne_zero H'.herm i) _ (ev_eigen H'.herm i)]) hL)
    (fun i => by positivity)
    (fun i hw => eig_lower H' (dot_ff_curlTest (plaqJ 0) k') i fun h0 => hw (by rw [g0, h0]; simp))
    (by rw [sum_w]; exact mul_le_mul_of_nonneg_left (vsq_ff_curlTest_le (plaqJ 0) k') hc.le)
  refine le_of_eq_of_le ?_ (key.trans (le_of_eq ?_))
  · exact Finset.sum_congr rfl fun mm _ => by ring
  · unfold Lib.Misc.rho; ring_nf

/-- **The core estimate.** -/
theorem core_bound {N : ℕ} {ε : ℝ} {Kc : Construction N ε} (hlam : lamStarE Kc.params ≠ ⊤) {CP : ℝ}
    (hPoly : M456.Filters.PolyClaims (lamStarE Kc.params).toReal CP) {c ν C : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hC : 0 < C) (hB : ∀ m, M2.KmAll.Body c ν C (Kseq Kc.params m) (fun k => Ghat Kc.b Kc.r m (realK k))) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ m j : ℕ, 2 ≤ j →
      ∑ mm ∈ (DP (chiPoly (lamStarE Kc.params).toReal j)).support ×ˢ
          (DP (chiPoly (lamStarE Kc.params).toReal j)).support,
        (DP (chiPoly (lamStarE Kc.params).toReal j)).coeff mm.1 *
          (DP (chiPoly (lamStarE Kc.params).toReal j)).coeff mm.2 *
        (pairM (Cm Kc.params m) (uK (Kseq Kc.params m) (mm.1 1)) (uK (Kseq Kc.params m) (mm.2 0)) *
          pairM (Cm Kc.params m) (uK (Kseq Kc.params m) (mm.2 1)) (uK (Kseq Kc.params m) (mm.1 0))) ≤
        Cc * ((j : ℝ) ^ 8)⁻¹ := by
  set κ : ℝ := 4 / Real.pi ^ 2
  have hκ : 0 < κ := by positivity
  have hI0 : 0 ≤ Lib.Misc.I0 := integral_nonneg fun k => by positivity
  have hCP : 0 ≤ CP := (chi_of_poly hPoly ENNReal.toReal_nonneg le_rfl).1
  refine ⟨((2 * Real.pi) ^ 8)⁻¹ * (CP ^ 2 * (c⁻¹) ^ 2) * (8 * Lib.Misc.I0 / (c * κ) ^ 2) ^ 2, by positivity,
    fun m j hj => ?_⟩
  set K := Kseq Kc.params m
  set L := (lamStarE Kc.params).toReal
  set P := chiPoly L j
  have hop := (op_toReal_le Kc.params hlam m).1
  have hKd : KData K c C c⁻¹ := kdata_of_body hc hν hC (hB m) hop
  have hχ := (chi_of_poly hPoly ENNReal.toReal_nonneg hj).2.2
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have ha : 0 < (j : ℝ) ^ 2 * c := by positivity
  set ρ := Lib.Misc.rho ((j : ℝ) ^ 2 * c)
  have hρi : Integrable ρ (volume.restrict kbox) :=
    integrableOn_of_continuous (Lib.Misc.continuous_rho ha.le)
  have hpt : ∀ᵐ k ∂(volume.restrict kbox), ∀ᵐ k' ∂(volume.restrict kbox),
      ∑ mm ∈ (DP P).support ×ˢ (DP P).support,
        ((DP P).coeff mm.1 * (DP P).coeff mm.2 * Fab K (mm.1 1) (mm.2 0) k) * Fab K (mm.2 1) (mm.1 0) k' ≤
      CP ^ 2 * (c⁻¹) ^ 2 * ρ k * ρ k' := by
    filter_upwards [ae_good hKd] with k hk
    filter_upwards [ae_good hKd] with k' hk'
    exact pt_good hKd hχ (two_op_le hlam m) hk hk'
  have hit := iter_bound (μ := volume.restrict kbox) ((DP P).support ×ˢ (DP P).support)
    (fun mm k => (DP P).coeff mm.1 * (DP P).coeff mm.2 * Fab K (mm.1 1) (mm.2 0) k)
    (fun mm k => Fab K (mm.2 1) (mm.1 0) k) (fun mm => (integrable_Fab hKd _ _).const_mul _)
    (fun mm => integrable_Fab hKd _ _) hρi hpt
  have hρb := Lib.Misc.integral_rho_le ha
  have hρ0 : 0 ≤ ∫ k in kbox, ρ k := integral_nonneg fun k => Lib.Misc.rho_nonneg ha.le k
  have hCm : Cm Kc.params m = covKernel fun k => K.transInv k := rfl
  simp_rw [hCm, pairM_uK hKd]
  calc ∑ mm ∈ (DP P).support ×ˢ (DP P).support, (DP P).coeff mm.1 * (DP P).coeff mm.2 *
        (((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, Fab K (mm.1 1) (mm.2 0) k) *
          (((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, Fab K (mm.2 1) (mm.1 0) k))
      = ((2 * Real.pi) ^ 8)⁻¹ * ∑ mm ∈ (DP P).support ×ˢ (DP P).support,
          (∫ k in kbox, (DP P).coeff mm.1 * (DP P).coeff mm.2 * Fab K (mm.1 1) (mm.2 0) k) *
            (∫ k in kbox, Fab K (mm.2 1) (mm.1 0) k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun mm _ => ?_
        rw [integral_const_mul]
        have : ((2 * Real.pi) ^ 8)⁻¹ = ((2 * Real.pi) ^ 4)⁻¹ * ((2 * Real.pi) ^ 4)⁻¹ := by
          rw [← mul_inv, ← pow_add]
        rw [this]; ring
    _ ≤ ((2 * Real.pi) ^ 8)⁻¹ * (CP ^ 2 * (c⁻¹) ^ 2 * (∫ k in kbox, ρ k) ^ 2) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ ((2 * Real.pi) ^ 8)⁻¹ * (CP ^ 2 * (c⁻¹) ^ 2 * (8 * Lib.Misc.I0 / ((j : ℝ) ^ 2 * c * κ) ^ 2) ^ 2) := by
        gcongr
    _ = ((2 * Real.pi) ^ 8)⁻¹ * (CP ^ 2 * (c⁻¹) ^ 2) * (8 * Lib.Misc.I0 / (c * κ) ^ 2) ^ 2 *
          ((j : ℝ) ^ 8)⁻¹ := by
        field_simp

end YMFlow.M456.Proofs.QuadApprox
