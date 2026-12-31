module

public import SigmaModel.Statements.Geom.SphereNet
public import SigmaModel.Statements.Geom.ProfileSampling

/-!
# Assembly for b.sphere-net and b.del.profile, P2:L4596–4602, L3982–3986

The cap estimate is already proved in Bg.SpherePolar.cap_bounds. Here its
upper bound is an input, so the statement layer does not import proofs.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SigmaModel

theorem cubeBoundaryAvoidance_of_net
    (hnet : CubeBoundarySphereNet.Stmt)
    (hcap : ∀ n : ℕ, 3 ≤ n → ∃ A : ℝ, 0 < A ∧
      ∀ (v : Sph n) r, 0 < r →
        sphUnif n (ball v r) ≤ ENNReal.ofReal (A * r ^ (n - 1))) :
    CubeBoundaryAvoidance.Stmt := by
  intro m n hm hm' hmn K
  have hn : 3 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  have := isProbabilityMeasure_sphUnif hn₀
  obtain ⟨A, hA, hcap⟩ := hcap n hn
  obtain ⟨C, hC, hnet⟩ := hnet m n hm hm' hmn K
  let B : ℝ := A * 2 ^ (n - 1) * C
  have hB : 0 < B := by dsimp [B]; positivity
  let ε : ℝ := min 1 (1 / (2 * B))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεB : ε ≤ 1 / (2 * B) := min_le_right _ _
  refine ⟨ε, hε, hε₁, ?_⟩
  intro f hf
  obtain ⟨N, u, hN, hcover⟩ := hnet ε hε hε₁ f hf
  let U := ⋃ i : Fin N, ball (f (u i)) (2 * ε)
  have hpowers : ε ^ (n - 1) = ε ^ (m - 1) * ε ^ (n - m) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow : ε ^ (n - m) ≤ ε := by
    calc
      ε ^ (n - m) ≤ ε ^ (1 : ℕ) := pow_le_pow_of_le_one hε.le hε₁ (by omega)
      _ = ε := pow_one ε
  have hsize : (N : ℝ) * (A * (2 * ε) ^ (n - 1)) ≤ B * ε := by
    rw [mul_pow, hpowers]
    calc
      (N : ℝ) * (A * (2 ^ (n - 1) * (ε ^ (m - 1) * ε ^ (n - m)))) =
          A * 2 ^ (n - 1) * ((N : ℝ) * ε ^ (m - 1)) * ε ^ (n - m) := by ring
      _ ≤ A * 2 ^ (n - 1) * C * ε ^ (n - m) := by gcongr
      _ ≤ B * ε := by
        exact mul_le_mul_of_nonneg_left hpow hB.le
  have htotal : B * ε < 1 := by
    have h := mul_le_mul_of_nonneg_left hεB hB.le
    have heq : B * (1 / (2 * B)) = (1 / 2 : ℝ) := by field_simp
    rw [heq] at h
    linarith
  have hmeasure : sphUnif n U ≤ ENNReal.ofReal ((N : ℝ) * (A * (2 * ε) ^ (n - 1))) := calc
    sphUnif n U ≤ ∑' i : Fin N, sphUnif n (ball (f (u i)) (2 * ε)) :=
      measure_iUnion_le _
    _ ≤ ∑' _ : Fin N, ENNReal.ofReal (A * (2 * ε) ^ (n - 1)) :=
      ENNReal.tsum_le_tsum (fun i => hcap _ _ (by positivity))
    _ = _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  have hproper : U ≠ univ := by
    intro h
    rw [h, measure_univ] at hmeasure
    have hle : ENNReal.ofReal 1 ≤
        ENNReal.ofReal ((N : ℝ) * (A * (2 * ε) ^ (n - 1))) := by simpa using hmeasure
    exact (not_le_of_gt (hsize.trans_lt htotal))
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle)
  obtain ⟨p, hp⟩ := Set.nonempty_compl.2 hproper
  refine ⟨p, ?_⟩
  intro v
  obtain ⟨i, hi⟩ := hcover v
  have hnball : p ∉ ball (f (u i)) (2 * ε) :=
    fun h => hp (Set.mem_iUnion.2 ⟨i, h⟩)
  have hd : 2 * ε ≤ dist p (f (u i)) := not_lt.mp (mt mem_ball.mpr hnball)
  have htri := dist_triangle p (f v) (f (u i))
  linarith

/-- The cutoff comparison and anisotropic formula imply the round upper
bound used by the insertion estimates. The lower bound is the radial area lemma. -/
theorem insertionRoundUpper_of_comparison
    (henergy : InsertionAnisotropicEnergy.Stmt)
    (hcut : InsertionCutoffEnergy.Stmt) :
    ∀ ψ, InsertionCutoff ψ → ∃ C : ℝ, 0 < C ∧
      ∀ D t : ℝ, 1 ≤ D → 0 < t →
        let q := insertionProfile ψ (D * t) t (ContinuousLinearEquiv.refl ℝ E2)
        Integrable (insertionEnergyDensity q) ∧
          insertionEnergy q ≤ 4 * Real.pi + C / D ^ 2 := by
  intro ψ hψ
  obtain ⟨C, hC, hcut⟩ := hcut ψ hψ 1 le_rfl
  refine ⟨C, hC, ?_⟩
  intro D t hD ht
  let A := ContinuousLinearEquiv.refl ℝ E2
  have hA : ‖A.toContinuousLinearMap‖ ≤ 1 := by
    change ‖ContinuousLinearMap.id ℝ E2‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  have hA' : ‖A.symm.toContinuousLinearMap‖ ≤ 1 := hA
  obtain ⟨hint, _, hcompare⟩ := hcut A hA hA' D t hD ht
  refine ⟨hint, ?_⟩
  obtain ⟨_, _, hformula⟩ := henergy A t ht
  have huncut :
      insertionEnergy (insertionProfile (fun _ => 1) 1 t A) = 4 * Real.pi := by
    have hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1 := by
      change LinearMap.det (LinearMap.id : E2 →ₗ[ℝ] E2) = 1
      simp
    rw [hformula, hdet]
    simp [A]
    ring
  have hle := (abs_le.mp hcompare).2
  rw [huncut] at hle
  linarith

/-- Combine the signed-kernel Taylor estimate and translated Riemann sum,
keeping the constant uniform in the centre, kernel and scale. -/
theorem insertionSampling_of_taylor_riemann
    (hTaylor : InsertionKernelTaylor.Stmt) (hRiemann : InsertionProfileRiemann.Stmt) :
    InsertionKernelSampling.Stmt := by
  intro ψ hψ D M hD hM
  obtain ⟨C₁, hC₁, hTaylor⟩ := hTaylor ψ hψ D M hD hM
  obtain ⟨C₂, hC₂, hRiemann⟩ := hRiemann ψ hψ D hD
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro K ε hε hK
  dsimp only
  intro hs hMs hm t ht a
  obtain ⟨he, _, hT⟩ := hTaylor K ε hε hK hs hMs hm t ht a
  obtain ⟨_, hint, hR⟩ := hRiemann t ht a
  refine ⟨he, hint, ?_⟩
  calc
    _ ≤ _ := abs_sub_le _ (∑' z : Bg.Lattice,
      insertionEnergyDensity (insertionProfile ψ (D * t) t
        (ContinuousLinearEquiv.refl ℝ E2)) (WithLp.toLp 2 (fun i => (z i : ℝ)) - a)) _
    _ ≤ C₁ * (t⁻¹ + ε) + C₂ / t := add_le_add hT hR
    _ ≤ (C₁ + C₂) * (t⁻¹ + ε) := by
      rw [div_eq_mul_inv]
      nlinarith [mul_nonneg hC₂.le hε]

end SigmaModel
