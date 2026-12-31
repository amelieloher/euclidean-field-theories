module

public import SigmaModel.Proofs.Point.SlowTests.PlaneLimit
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation

/-! PointSlowTests (t.slow, L7386–L7394), including the periodic plane limit. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

namespace PointSlow

open ModelClosable

private structure TorusTest {n : ℕ} (F : LocalFun (Site 0 0) n) (β c C : ℝ)
    (R : ℕ) [NeZero R] where
  test : LocalFun (Site R R) n
  inj : Set.InjOn (toTorus R) (F.sites : Set (Site 0 0))
  support_le : test.sites ⊆ F.sites.image (toTorus R)
  val_eq : ∀ q, test.val q = F.val (q ∘ toTorus R) -
    ∫ η, F.val (η ∘ toTorus R) ∂torusLaw β R R n
  invariant : ∀ A q, test.val (rotConfig A q) = test.val q
  variance : c ^ 2 ≤ varL2 (torusLaw β R R n) test.val
  energy : (∫ q, ∑ x : Site R R, ‖test.grad q x‖ ^ 2 ∂torusLaw β R R n) ≤ C / tBeta n β

private theorem xi_zero (n : ℕ) (β : ℝ) :
    (rBeta n β ^ (-2 : ℤ) + 0 / β).sqrt⁻¹ = rBeta n β := by
  have hp : 0 < rBeta n β := Real.exp_pos _
  rw [zero_div, add_zero, show (-2 : ℤ) = -(2 : ℤ) from rfl, zpow_neg]
  norm_num only [zpow_ofNat]
  rw [Real.sqrt_inv, Real.sqrt_sq hp.le, inv_inv]

private theorem common_tests (h : RangeTests.Stmt) (n : ℕ) (hn : 3 ≤ n)
    (a : ℝ) (ha : 0 < a) :
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ F : LocalFun (Site 0 0) n,
        ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
          Nonempty (TorusTest F β c C R) := by
  classical
  obtain ⟨C₀, c, C, β₀, hC₀, hc, hC, hβ₀, htests⟩ := h n hn a ha
  refine ⟨c, C, β₀, hc, hC, hβ₀, fun β hβ => ?_⟩
  have hβp : 0 < β := hβ₀.trans_le hβ
  obtain ⟨F, G, _, _, _, _, ht⟩ :=
    htests β 0 hβ le_rfl (div_nonneg hβp.le (sq_nonneg C₀))
  simp only [xi_zero] at ht
  refine ⟨F, fun R _ hR hRa => ?_⟩
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
  obtain ⟨hd, FR, GR, hsF, _, hvF, _, _, hinv, _, hnG, hE, hP⟩ := ht R hR hRa
  have he : Set.InjOn (toTorus R) (F.sites : Set (Site 0 0)) :=
    (injOn_of_dist (F.sites ∪ G.sites) hd).mono (by
      intro x hx
      exact Finset.mem_union_left _ hx)
  have hmean : (∫ q, FR.val q ∂μ) = 0 := by
    simp_rw [hvF]
    exact centered_mean μ ((continuous_val F).comp
      (continuous_pi fun x => continuous_apply (toTorus R x)))
  have hvar := variance_of_pairing μ FR GR c hc hmean hnG
    (hP 0 le_rfl (div_nonneg hβp.le (sq_nonneg _)))
  have hmono : (∫ q, ∑ x : Site R R, ‖FR.grad q x‖ ^ 2 ∂μ) ≤
      ∫ q, ∑ x : Site R R, (‖FR.grad q x‖ ^ 2 + ‖GR.grad q x‖ ^ 2) ∂μ := by
    apply integral_mono
    · exact Continuous.integrable_of_hasCompactSupport
        (continuous_finsetSum _ fun x _ => (continuous_grad FR x).norm.pow 2)
        (HasCompactSupport.of_compactSpace _)
    · exact Continuous.integrable_of_hasCompactSupport (continuous_finsetSum _ fun x _ =>
        ((continuous_grad FR x).norm.pow 2).add ((continuous_grad GR x).norm.pow 2))
        (HasCompactSupport.of_compactSpace _)
    · intro q
      exact Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (sq_nonneg _)
  have hr : rBeta n β ≠ 0 := (Real.exp_pos _).ne'
  have hscale : C * β / rBeta n β ^ 2 = C / tBeta n β := by
    unfold tBeta
    field_simp
  exact ⟨⟨FR, he, hsF, hvF, fun A q => (hinv A q).1, hvar,
    hmono.trans (hE.trans_eq hscale)⟩⟩

private theorem torus_preserving {n R : ℕ} [NeZero R] (β : ℝ) (v : Sph n)
    (A : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (rotConfig A) (torusLaw β R R n) (torusLaw β R R n) := by
  have hc : Continuous (rotConfig A : Config (Site R R) n → Config (Site R R) n) := by
    apply continuous_pi
    intro x
    exact Continuous.subtype_mk (A.continuous.comp
      (continuous_subtype_val.comp (continuous_apply x))) _
  exact ⟨hc.measurable, (Bg.CondLawRotation.proof n R R β ∅ (fun _ => v) A).2.2⟩

private theorem torus_pair {n R : ℕ} [NeZero R] {β c C : ℝ}
    {F : LocalFun (Site 0 0) n} (T : TorusTest F β c C R) (v : Sph n)
    [IsProbabilityMeasure (torusLaw β R R n)] :
    ∃ p : WithLp 2 (FunL2 (torusLaw β R R n) × FormL2 (torusLaw β R R n)),
      p ∈ gradGraph (torusLaw β R R n) ∧ IsSOInvariant (torusLaw β R R n) p.fst ∧
      c ^ 2 ≤ varL2 (torusLaw β R R n) p.fst ∧ ‖p.snd‖ ^ 2 ≤ C / tBeta n β := by
  let μ := torusLaw β R R n
  let p := cylinderPair μ T.test
  refine ⟨p, cylinderPair_mem μ T.test,
    invariant_ae μ (cylinderPair_val μ T.test) (torus_preserving β v) T.invariant, ?_, ?_⟩
  · rw [var_ae μ (cylinderPair_val μ T.test)]
    exact T.variance
  · rw [cylinderPair_energy μ T.test]
    refine le_trans ?_ T.energy
    apply integral_mono
    · exact Continuous.integrable_of_hasCompactSupport
        (continuous_finsetSum _ fun x _ => (continuous_grad T.test x).norm.pow 2)
        (HasCompactSupport.of_compactSpace _)
    · exact Continuous.integrable_of_hasCompactSupport
        (continuous_finsetSum _ fun x _ => (continuous_grad T.test x).norm.pow 2)
        (HasCompactSupport.of_compactSpace _)
    · intro q
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)

private theorem plane_pair {n : ℕ} (hn : 0 < n) {a β c C : ℝ}
    (F : LocalFun (Site 0 0) n) (v : Sph n)
    (ht : ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
      Nonempty (TorusTest F β c C R))
    (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ] (hμ : IsPlaneLimit β μ) :
    ∃ p : WithLp 2 (FunL2 μ × FormL2 μ),
      p ∈ gradGraph μ ∧ IsSOInvariant μ p.fst ∧ c ^ 2 ≤ varL2 μ p.fst ∧
        ‖p.snd‖ ^ 2 ≤ C / tBeta n β := by
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (a * rBeta n β)
  have hlarge : ∀ᶠ R : ℕ in atTop, a * rBeta n β ≤ ↑(R + 3 : ℕ) :=
    eventually_atTop.mpr ⟨R₀, fun R hR => hR₀.trans (by exact_mod_cast (show R₀ ≤ R + 3 by omega))⟩
  have hbounds : ∀ᶠ R : ℕ in atTop,
      c ^ 2 ≤ varL2 (torusLaw β (R + 3) (R + 3) n) (fun q => F.val (q ∘ toTorus (R + 3))) ∧
      (∫ q, ∑ x ∈ F.sites, ‖F.grad (q ∘ toTorus (R + 3)) x‖ ^ 2
        ∂torusLaw β (R + 3) (R + 3) n) ≤ C / tBeta n β ∧
      (∀ A q, F.val (rotConfig A q) = F.val q) := by
    filter_upwards [hlarge] with R hR
    obtain ⟨T⟩ := ht (R + 3) (by omega) hR
    let ν := torusLaw β (R + 3) (R + 3) n
    let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β _ _
    have hv : T.test.val = fun q => F.val (q ∘ toTorus (R + 3)) -
        ∫ η, F.val (η ∘ toTorus (R + 3)) ∂ν := funext T.val_eq
    refine ⟨?_, ?_, invariant_pull F T.test _ T.inj v _ T.val_eq T.invariant⟩
    · have h := T.variance
      have hcont : Continuous (fun q : Config (Site (R + 3) (R + 3)) n =>
          F.val (q ∘ toTorus (R + 3))) := (continuous_val F).comp
        (continuous_pi fun x => continuous_apply (toTorus (R + 3) x))
      rw [hv, var_centered ν hcont] at h
      exact h
    · have h := T.energy
      simp_rw [energy_pull F T.test _ T.inj T.support_le _ T.val_eq] at h
      exact h
  have hvar := ge_of_tendsto (variance_limit hn hμ F) (hbounds.mono fun _ h => h.1)
  have hE := le_of_tendsto (energy_limit hμ F v) (hbounds.mono fun _ h => h.2.1)
  obtain ⟨_, _, _, hinv⟩ := hbounds.exists
  let p := cylinderPair μ F
  refine ⟨p, cylinderPair_mem μ F,
    invariant_ae μ (cylinderPair_val μ F) (plane_preserving hn hμ) hinv, ?_, ?_⟩
  · rw [var_ae μ (cylinderPair_val μ F)]
    exact hvar
  · rw [cylinderPair_energy μ F]
    exact hE

end PointSlow

/-- Slow invariant tests, L7386–L7394, from the common finite-volume range tests. -/
theorem PointSlowTests.proof_of (h : RangeTests.Stmt) : PointSlowTests.Stmt := by
  intro n hn a ha
  obtain ⟨c, C, β₀, hc, hC, hβ₀, ht⟩ := PointSlow.common_tests h n hn a ha
  refine ⟨c ^ 2, C, β₀, by positivity, hC, hβ₀, ?_⟩
  intro β hβ R μ hprob hLaw
  obtain ⟨F, hF⟩ := ht β hβ
  have hn' : 0 < n := by omega
  let v : Sph n := ⟨EuclideanSpace.single (⟨0, hn'⟩ : Fin n) (1 : ℝ), by simp⟩
  cases hLaw with
  | torus R h3 hR =>
    obtain ⟨T⟩ := hF R h3 hR
    exact PointSlow.torus_pair T v
  | plane μ hμ =>
    exact PointSlow.plane_pair hn' F v hF μ hμ

end SigmaModel
