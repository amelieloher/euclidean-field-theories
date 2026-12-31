module

public import SigmaModel.Proofs.Grad.ResidualPoincare.SiteGradient
public import SigmaModel.Proofs.Stiff.Convexity.Blocks
public import SigmaModel.Proofs.Stiff.Convexity.Spin
public import SigmaModel.Proofs.Stiff.WallLimit.Geometry
public import SigmaModel.Proofs.Spin.Auxiliary.ChartJets
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets

/-!
# GradResidualPoincare: the truncated spin chart (P2:L2465–2467, L3597–3599)

The spin map in truncated tangent coordinates has a derivative bounded uniformly in the
radius and the frames. A smooth test composed with it has polynomial jets, and its Euclidean
gradient is bounded by the site gradient of the test.
-/

public section

namespace SigmaModel.GradResidualPoincare

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.ConditionalConvexity
open Filter Set
open scoped Topology

variable {d : ℕ}

/-- The derivative of one truncated spin is tangent and bounded by a constant which depends
only on the cut profile. -/
theorem exists_spin_derivative (χ : PassProfile (1/32) (1/16)) :
    ∃ K : ℝ, 0 < K ∧ ∀ τ : ℝ, 0 < τ → τ < 1 →
      ∀ (T : Amb (d+1)) (e : Amb d →ₗᵢ[ℝ] Amb (d+1)), ‖T‖ = 1 → (∀ a, inner ℝ T (e a) = 0) →
      ∀ z : Amb d, ∃ A : Amb d →L[ℝ] Amb (d+1),
        HasFDerivAt (fun y => spinAt T e (cutCoord χ τ y)) A z ∧
        ∀ v, inner ℝ (spinAt T e (cutCoord χ τ z)) (A v) = 0 ∧ ‖A v‖ ≤ K * ‖v‖ := by
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (cutCoord χ 1 : Amb d → Amb d) := cut_contDiff χ one_pos
  obtain ⟨M, hM⟩ := ((cut_compact (d := d) χ one_pos).fderiv ℝ).exists_bound_of_continuous
    (hc1.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨2 * M + 1, by linarith, fun τ hτ hτ1 T e hT he z => ?_⟩
  have hscale : (cutCoord χ τ : Amb d → Amb d) = fun y => τ • cutCoord χ 1 (τ⁻¹ • y) := by
    funext y
    simp only [cutCoord, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, div_one,
      inv_mul_eq_div]
    rw [smul_comm τ, smul_smul τ, mul_inv_cancel₀ hτ.ne', one_smul]
  set L : Amb d →L[ℝ] Amb d := fderiv ℝ (cutCoord χ 1) (τ⁻¹ • z) with hL
  have hcut : HasFDerivAt (cutCoord χ τ : Amb d → Amb d) L z := by
    have h1 : HasFDerivAt (fun y : Amb d => τ⁻¹ • y)
        (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)) z := (hasFDerivAt_id z).const_smul τ⁻¹
    have h2 := (((hc1.differentiable (by simp) (τ⁻¹ • z)).hasFDerivAt.comp z h1).const_smul τ)
    have h3 : τ • (L.comp (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d))) = L := by
      ext1 v
      simp [smul_smul, mul_inv_cancel₀ hτ.ne']
    rw [← hL, h3] at h2
    rw [hscale]
    exact h2
  set u : Amb d := cutCoord χ τ z with hu
  have hun : ‖u‖ ≤ 1/16 := (norm_cut_le χ hτ z).trans (by linarith)
  have hpos : (1:ℝ)/4 ≤ 1 - ‖u‖^2 := by nlinarith [norm_nonneg u]
  set s : ℝ := Real.sqrt (1 - ‖u‖^2) with hs
  have hs0 : 1/2 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hspos : 0 < s := by linarith
  set ds : Amb d →L[ℝ] ℝ := -(s⁻¹ • (innerSL ℝ u).comp L) with hds
  have hsq : HasFDerivAt (fun y => Real.sqrt (1 - ‖cutCoord χ τ y‖^2)) ds z := by
    have h := (hcut.norm_sq.const_sub 1).sqrt (by rw [← hu]; linarith)
    refine h.congr_fderiv ?_
    ext v
    rw [← hu, ← hs]
    simp only [hds, FunLike.coe_smul, _root_.neg_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    field_simp
    ring
  refine ⟨ds.smulRight T + e.toContinuousLinearMap.comp L,
    (hsq.smul_const T).add (e.toContinuousLinearMap.hasFDerivAt.comp z hcut), fun v => ?_⟩
  have hdsv : ds v = -(inner ℝ u (L v) / s) := by
    simp only [hds, _root_.neg_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, inv_mul_eq_div]
  have hAv : (ds.smulRight T + e.toContinuousLinearMap.comp L) v = ds v • T + e (L v) := rfl
  rw [hAv]
  refine ⟨?_, ?_⟩
  · have hTT : inner ℝ T T = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
    have h1 : inner ℝ (e u) T = 0 := by rw [real_inner_comm, he]
    rw [spinAt, ← hs]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hTT, he, h1, e.inner_map_map, hdsv]
    field_simp
    ring
  · have hLv : ‖L v‖ ≤ M * ‖v‖ := L.le_of_opNorm_le (hM _) v
    have h1 : |ds v| ≤ ‖L v‖ := by
      rw [hdsv, abs_neg, abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm ‖L v‖]
      exact mul_le_mul_of_nonneg_right (hun.trans (by linarith)) (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hT, mul_one, Real.norm_eq_abs, e.norm_map]
    nlinarith [norm_nonneg v]

section Sites

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The truncated coordinates of all sites. -/
@[expose] noncomputable def cutSites (χ : PassProfile (1/32) (1/16)) (τ : ℝ)
    (z : EuclidCoords X d) : X → Amb d :=
  fun x => cutCoord χ τ (euclidSite z x)

/-- The spins of all sites in tangent coordinates. -/
@[expose] noncomputable def siteSpins (T : X → Amb (d+1)) (e : X → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (u : X → Amb d) : X → Amb (d+1) :=
  fun x => spinAt (T x) (e x) (u x)

omit [DecidableEq X] in
/-- A smooth test composed with the truncated spin chart has polynomial jets. -/
theorem hasPolynomialJets_spin (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ < 1) (T : X → Amb (d+1)) (e : X → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (hT : ∀ x, ‖T x‖ = 1) (he : ∀ x a, inner ℝ (T x) (e x a) = 0)
    (H : Config X (d+1) → ℝ)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ)) :
    Bg.HasPolynomialJets (fun z : EuclidCoords X d =>
      normalizedExtension H (siteSpins T e (cutSites χ τ z))) := by
  have hc := cut_contDiff (d := d) χ hτ
  have hK : IsCompact (Set.univ.pi fun _ : X => Metric.closedBall (0 : Amb d) (τ/16)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ z : EuclidCoords X d, cutSites χ τ z ∈
      Set.univ.pi fun _ : X => Metric.closedBall (0 : Amb d) (τ/16) := by
    intro z x _
    rw [mem_closedBall_zero_iff]
    exact norm_cut_le χ hτ _
  have hjets : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : EuclidCoords X d, LiftFlatScore.JetAt r (cutSites χ τ) z C := by
    intro r
    have hj : ∀ j : ℕ, ∃ C : ℝ, ∀ w : Amb d, ‖iteratedFDeriv ℝ j (cutCoord χ τ) w‖ ≤ C :=
      fun j => ((cut_compact χ hτ).iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
        (hc.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top))
    choose C hC using hj
    have hC0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0)
    set B := ∑ j ∈ Finset.range (r+1),
      C j * ∑ x : X, ‖(siteL x : EuclidCoords X d →L[ℝ] _)‖ ^ j with hB
    have hterm : ∀ j, 0 ≤ C j * ∑ x : X, ‖(siteL x : EuclidCoords X d →L[ℝ] _)‖ ^ j :=
      fun j => mul_nonneg (hC0 j) (Finset.sum_nonneg fun _ _ => by positivity)
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hterm j
    refine ⟨B, hB0, fun z => SpinAuxPotential.jet_pi hB0 fun x => ?_⟩
    have h : ContDiff ℝ r (cutCoord χ τ : Amb d → Amb d) :=
      hc.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    refine ⟨(h.comp (siteL x).contDiff).contDiffAt, fun j hj => ?_⟩
    have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
    change ‖iteratedFDeriv ℝ j (cutCoord χ τ ∘ siteL x) z‖ ≤ B
    rw [(siteL x).iteratedFDeriv_comp_right h z hj']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => hterm j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    exact mul_le_mul (hC j _) (Finset.single_le_sum
      (f := fun x : X => ‖(siteL x : EuclidCoords X d →L[ℝ] _)‖ ^ j)
      (fun _ _ => by positivity) (Finset.mem_univ x)) (by positivity) (hC0 j)
  refine LiftUncut.polynomialJets_compact hK hmem hjets
    (g := fun u => normalizedExtension H (siteSpins T e u)) fun u hu => ?_
  have hu1 : ∀ x, ‖u x‖ < 1 := fun x => by
    have h := hu x (Set.mem_univ x)
    rw [mem_closedBall_zero_iff] at h
    linarith
  have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (siteSpins T e) u := by
    refine contDiffAt_pi.mpr fun x => ?_
    have hx : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : X → Amb d => u x) u :=
      (contDiff_apply ℝ (Amb d) x).contDiffAt
    have h0 : 1 - ‖u x‖^2 ≠ 0 := by
      have h := pow_lt_one₀ (norm_nonneg (u x)) (hu1 x) two_ne_zero
      exact (sub_pos.mpr h).ne'
    exact (((contDiffAt_const.sub (hx.norm_sq ℝ)).sqrt h0).smul contDiffAt_const).add
      ((e x).toContinuousLinearMap.contDiff.contDiffAt.comp u hx)
  have hunit : ∀ x, ‖siteSpins T e u x‖ = 1 := fun x =>
    ConditionalWallLimit.norm_spinAt (e x) (hT x) (he x) (hu1 x).le
  have hmemU : siteSpins T e u ∈ ambientChart (Set.univ : Set (Config X (d+1))) :=
    ⟨fun x h => by simpa [h] using hunit x, trivial⟩
  exact (hH.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ isOpen_univ).mem_nhds
    hmemU)).comp u hsm

/-- The Euclidean gradient of a test in tangent coordinates is bounded by its site gradient. -/
theorem sum_sq_coordDeriv_spin_le (χ : PassProfile (1/32) (1/16)) {τ K : ℝ}
    (T : X → Amb (d+1)) (e : X → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (hA : ∀ x (z : Amb d), ∃ A : Amb d →L[ℝ] Amb (d+1),
      HasFDerivAt (fun y => spinAt (T x) (e x) (cutCoord χ τ y)) A z ∧
      ∀ v, inner ℝ (spinAt (T x) (e x) (cutCoord χ τ z)) (A v) = 0 ∧ ‖A v‖ ≤ K * ‖v‖)
    (H : Config X (d+1) → ℝ)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ))
    (z : EuclidCoords X d) (q : Config X (d+1))
    (hq : (fun x => (q x : Amb (d+1))) = siteSpins T e (cutSites χ τ z)) :
    ∑ c, euclidGrad (fun z => normalizedExtension H (siteSpins T e (cutSites χ τ z))) z c ^ 2 ≤
      K^2 * ∑ x, siteDerivativeSq H q x := by
  choose A hAd hAv using fun x => hA x (euclidSite z x)
  set Φ : EuclidCoords X d → X → Amb (d+1) := fun z => siteSpins T e (cutSites χ τ z) with hΦ
  set Φ' : EuclidCoords X d →L[ℝ] X → Amb (d+1) :=
    ContinuousLinearMap.pi fun x => (A x).comp (siteL x) with hΦ'
  have hd : HasFDerivAt Φ Φ' z := by
    refine hasFDerivAt_pi.mpr fun x => ?_
    have h : HasFDerivAt (fun y => spinAt (T x) (e x) (cutCoord χ τ y)) (A x) (siteL x z) :=
      hAd x
    exact h.comp z (siteL x).hasFDerivAt
  have hmem : Φ z ∈ ambientChart (Set.univ : Set (Config X (d+1))) := by
    change siteSpins T e (cutSites χ τ z) ∈ _
    rw [← hq]
    exact CompactLocalCentres.ambientChart_coe _ q trivial
  have hHd := ((hH.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ isOpen_univ).mem_nhds
    hmem)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hHd.comp z hd
  have hder : fderiv ℝ (normalizedExtension H) (Φ z) = derivative H q := by
    change _ = fderiv ℝ (normalizedExtension H) (fun x => (q x : Amb (d+1)))
    rw [hq]
  have hgrad : ∀ (x : X) (k : Fin d),
      euclidGrad (fun z => normalizedExtension H (Φ z)) z (x, k) =
        derivative H q (Pi.single x (A x (EuclideanSpace.single k 1))) := by
    intro x k
    have hv : Φ' (Pi.single (x, k) 1) = Pi.single x (A x (EuclideanSpace.single k 1)) := by
      funext y
      change A y (siteL y (Pi.single (x, k) 1)) = _
      by_cases h : y = x
      · subst h
        rw [Pi.single_eq_same]
        congr 1
        ext a
        change (Pi.single (y, k) (1 : ℝ) : EuclidCoords X d) (y, a) = _
        simp [Pi.single_apply]
      · rw [Pi.single_eq_of_ne h]
        have h0 : siteL y (Pi.single (x, k) 1 : EuclidCoords X d) = 0 := by
          ext a
          change (Pi.single (x, k) (1 : ℝ) : EuclidCoords X d) (y, a) = 0
          simp [h]
        rw [h0, map_zero]
    change fderiv ℝ (normalizedExtension H ∘ Φ) z (Pi.single (x, k) 1) = _
    rw [hcomp.fderiv, hder, ContinuousLinearMap.comp_apply, hv]
  change ∑ c, euclidGrad (fun z => normalizedExtension H (Φ z)) z c ^ 2 ≤ _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [hgrad]
  have hqx : (q x : Amb (d+1)) = spinAt (T x) (e x) (cutCoord χ τ (euclidSite z x)) :=
    congrFun hq x
  refine sum_sq_derivative_le H q x (A x).toLinearMap (fun v => ?_) (fun v => (hAv x v).2)
  rw [hqx]
  exact (hAv x v).1

end Sites

end SigmaModel.GradResidualPoincare
