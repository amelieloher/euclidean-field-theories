module

public import SigmaModel.Proofs.Range.Bonds.TestGeometry
public import SigmaModel.Proofs.Range.Bonds.TestScaling
public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Range.Bonds.Response

/-! RelaxBondTests, common lower tests on the opposite unit bonds,
P2:L6358–6364, L6375–6389, L6456. -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace SigmaModel

namespace RangeBonds

private theorem norm_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) {M k : ℝ} (hk : 0 ≤ k) (hM : ‖x‖ ≤ M) (hkM : k * M ≤ 1) :
    ‖(k : ℂ) • x‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
  exact (mul_le_mul_of_nonneg_left hM hk).trans hkM

private theorem scaled_energy_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) {M β k C₀ C ξ : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hβ : 0 < β) (hM : 0 < M) (hξ : 0 < ξ) (hξC : ξ ≤ C₀) (hC : M * C₀ ^ 2 ≤ C)
    (he : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ M * β) :
    ‖(k : ℂ) • x‖ ^ 2 + ‖(k : ℂ) • y‖ ^ 2 ≤ C * β / ξ ^ 2 := by
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
  have h1 : k * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hk1
  have h2 : k * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg _) hk1
  have h3 := pow_le_pow_left₀ (mul_nonneg hk (norm_nonneg x)) h1 2
  have h4 := pow_le_pow_left₀ (mul_nonneg hk (norm_nonneg y)) h2 2
  refine (add_le_add h3 h4).trans (he.trans ?_)
  apply (le_div_iff₀ (by positivity : 0 < ξ ^ 2)).2
  have hξ2 := pow_le_pow_left₀ hξ.le hξC 2
  calc
    M * β * ξ ^ 2 ≤ M * β * C₀ ^ 2 := mul_le_mul_of_nonneg_left hξ2 (by positivity)
    _ = (M * C₀ ^ 2) * β := by ring
    _ ≤ C * β := mul_le_mul_of_nonneg_right hC hβ.le

private theorem bondPair_ae {R n : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] {β k : ℝ} (hβ : 0 ≤ β) :
    ( (k : ℂ) • relaxBondW μ β (relaxBondF R) : FunL2 μ) =ᵐ[μ]
      (fun q => (bondLocal (n := n) (0 : Site 0 0) (step 0 0 1) β k).val
        (q ∘ toTorus R) -
        ∫ η, (bondLocal (n := n) (0 : Site 0 0) (step 0 0 1) β k).val
          (η ∘ toTorus R) ∂μ) ∧
    ( (k : ℂ) • relaxBondW μ β (relaxBondG R) : FunL2 μ) =ᵐ[μ]
      (fun q => (bondLocal (n := n) (step 0 0 0) (step 0 0 0 + step 0 0 1) β k).val
        (q ∘ toTorus R) -
        ∫ η, (bondLocal (n := n) (step 0 0 0) (step 0 0 0 + step 0 0 1) β k).val
          (η ∘ toTorus R) ∂μ) := by
  have hF (q : Config (Site R R) n) :
      (bondLocal (n := n) (0 : Site 0 0) (step 0 0 1) β k).val (q ∘ toTorus R) =
        (k : ℂ) * relaxBondEnergy β (relaxBondF R) q := by
    rw [bondLocal_val, relaxBondEnergy_F hβ]
    simp only [Function.comp_apply, project_origin, PointLimit.toTorus_step]
    push_cast
    ring
  have hG (q : Config (Site R R) n) :
      (bondLocal (n := n) (step 0 0 0) (step 0 0 0 + step 0 0 1) β k).val (q ∘ toTorus R) =
        (k : ℂ) * relaxBondEnergy β (relaxBondG R) q := by
    rw [bondLocal_val, relaxBondEnergy_G hβ]
    simp only [Function.comp_apply, PointLimit.toTorus_add, PointLimit.toTorus_step]
    push_cast
    ring
  constructor
  · simpa only [hF] using scaled_bondW_ae μ β k (relaxBondF R)
  · simpa only [hG] using scaled_bondW_ae μ β k (relaxBondG R)

private theorem response_lower (response : RelaxBondResponse.Stmt) (n : ℕ) (hn : 3 ≤ n)
    (a : ℝ) (ha : 0 < a) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ β ≥ b, ∀ (R : ℕ) [NeZero R],
      3 ≤ R → a * rBeta n β ≤ R →
      ∀ [IsProbabilityMeasure (torusLaw β R R n)], ∀ v : ℝ, 0 ≤ v → v ≤ β →
        c ≤ (relaxScalarPairing v (relaxBondW (torusLaw β R R n) β (relaxBondG R))
          (relaxBondW (torusLaw β R R n) β (relaxBondF R))).re := by
  obtain ⟨_, c, hc, hlower, hlim⟩ := response n hn a ha
  obtain ⟨b, hb, h⟩ := hlim (c / 2) (by positivity)
  refine ⟨c / 2, b, by positivity, hb, ?_⟩
  intro β hβ R _ hR hRa _ v hv hv'
  have hβpos := hb.trans_le hβ
  have hu : 0 ≤ v / β := div_nonneg hv hβpos.le
  have hu' : v / β ≤ 1 := (div_le_one hβpos).2 hv'
  have hh := h β hβ R hR hRa (v / β) hu hu'
  rw [show β * (v / β) = v by field_simp] at hh
  have hl := hlower (v / β) hu hu'
  linarith only [(abs_le.mp hh).1, hl]

end RangeBonds

open RangeBonds in
theorem RelaxBondTests.proof : RelaxBondTests.Stmt := by
  have response := RelaxBondResponse.proof
  have energy := RelaxBondTestEnergy.proof
  classical
  intro n hn a ha C₀ hC₀
  obtain ⟨M, bE, hM, hbE, hE⟩ := energy n hn a ha
  obtain ⟨cR, bR, hcR, hbR, hR⟩ := response_lower response n hn a ha
  obtain ⟨bL, hbL⟩ := eventually_atTop.mp ((tendsto_rBeta hn).eventually_ge_atTop 1)
  let k := (max 1 M)⁻¹
  have hk : 0 < k := inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have hk1 : k ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hkM : k * M ≤ 1 := by
    calc
      _ ≤ k * max 1 M := mul_le_mul_of_nonneg_left (le_max_right _ _) hk.le
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let c := min (k ^ 2 * cR) C₀⁻¹
  let C := max 4 (M * C₀ ^ 2)
  let b := max (max bE bR) (max bL 1)
  have hCpos : 0 < C₀ := by linarith
  have hc : 0 < c := lt_min (by positivity) (inv_pos.mpr hCpos)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c, C, b, hc, hC, by dsimp [b]; positivity, ?_⟩
  intro β hβ
  have hb : bE ≤ β ∧ bR ≤ β ∧ bL ≤ β ∧ 1 ≤ β := by
    simpa only [b, max_le_iff, and_assoc] using hβ
  have hβpos : 0 < β := zero_lt_one.trans_le hb.2.2.2
  let F := bondLocal (n := n) (0 : Site 0 0) (step 0 0 1) β k
  let G := bondLocal (n := n) (step 0 0 0) (step 0 0 0 + step 0 0 1) β k
  refine ⟨F, G, rfl, rfl, ?_⟩
  intro z hz hz'
  let ξ := rangeLength n β z
  obtain ⟨hξ1, hξ2⟩ := rangeLength_bond_bounds n hβpos hC₀ (hbL β hb.2.2.1) hz hz'
  have hξ : 0 < ξ := lt_of_lt_of_le (by norm_num : 0 < (1 / 2 : ℝ)) hξ1
  have hmin : c * ξ ≤ 1 := by
    calc
      _ ≤ C₀⁻¹ * C₀ := mul_le_mul (min_le_right _ _) hξ2 hξ.le (by positivity)
      _ = 1 := inv_mul_cancel₀ hCpos.ne'
  have hmax : 2 ≤ C * ξ := by
    calc
      _ = 4 * (1 / 2 : ℝ) := by norm_num
      _ ≤ C * ξ := mul_le_mul (le_max_left _ _) hξ1 (by norm_num) hC.le
  have hsep (x : Site 0 0) (hx : x ∈ F.sites) (y : Site 0 0) (hy : y ∈ G.sites) :
      c * ξ ≤ siteDist x y :=
    hmin.trans (by exact_mod_cast bond_plane_dist x hx y hy)
  have hdiam (x : Site 0 0) (hx : x ∈ F.sites ∪ G.sites)
      (y : Site 0 0) (hy : y ∈ F.sites ∪ G.sites) :
      (siteDist x y : ℝ) ≤ C * ξ := by
    have hh : (siteDist x y : ℝ) ≤ 2 := by exact_mod_cast bond_plane_diam x hx y hy
    exact hh.trans hmax
  refine ⟨by change ({0, step 0 0 1} : Finset _).Nonempty; simp,
    by change ({step 0 0 0, step 0 0 0 + step 0 0 1} : Finset _).Nonempty; simp,
    hsep, hdiam, ?_⟩
  intro R _ hR3 hRa
  dsimp only
  intro _
  let μ := torusLaw β R R n
  have hproj (x : Site 0 0) (hx : x ∈ F.sites ∪ G.sites)
      (y : Site 0 0) (hy : y ∈ F.sites ∪ G.sites) :
      siteDist (toTorus R x) (toTorus R y) = siteDist x y :=
    bond_dist_project hR3 x hx y hy
  refine ⟨hproj, ?_⟩
  obtain ⟨f, g, hfi, hgi, hfg, hgg, hf, hg, hfn, hgn, he⟩ :=
    hE β hb.1 R hR3 hRa
  have hFproj : F.sites.image (toTorus R) = {0, step R R 1} := project_bondF R
  have hGproj : G.sites.image (toTorus R) = {step R R 0, step R R 0 + step R R 1} :=
    project_bondG R
  refine ⟨(k : ℂ) • f, (k : ℂ) • g, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, (gradGraph μ).smul_mem _ hfg, (gradGraph μ).smul_mem _ hgg,
      norm_scaled f.fst hk.le hfn hkM, norm_scaled g.fst hk.le hgn hkM, ?_, ?_, ?_, ?_⟩
    · rw [hFproj]
      simp
    · rw [hGproj]
      simp
    · rw [hFproj]
      exact invariantTest_scale μ _ f hfi k
    · rw [hGproj]
      exact invariantTest_scale μ _ g hgi k
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      rw [hproj x' (Finset.mem_union_left _ hx') y' (Finset.mem_union_right _ hy')]
      exact hsep x' hx' y' hy'
    · intro x hx y hy
      rw [← Finset.image_union] at hx hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      rw [hproj x' hx' y' hy']
      exact hdiam x' hx' y' hy'
    · exact scaled_energy_bound f.snd g.snd hk.le hk1 hβpos hM hξ hξ2
        (le_max_right _ _) he
    · intro v hv hv'
      change c ≤ (relaxScalarPairing v ((k : ℂ) • g.fst) ((k : ℂ) • f.fst)).re
      rw [scalar_pairing_scale, hf, hg, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
        (hR β hb.2.1 R hR3 hRa v hv (hv'.trans (min_le_left _ _))) (by positivity))
  · change ((k : ℂ) • f.fst : FunL2 μ) =ᵐ[μ] _
    rw [hf]
    exact (bondPair_ae μ hβpos.le (k := k)).1
  · change ((k : ℂ) • g.fst : FunL2 μ) =ᵐ[μ] _
    rw [hg]
    exact (bondPair_ae μ hβpos.le (k := k)).2

end SigmaModel
