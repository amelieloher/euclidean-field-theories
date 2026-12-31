module

public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S9.TunedTori

/-! Uniform site moments for the critical Langevin estimate, from (S3) and Theorem 9.4. -/

namespace Phi44.Proofs.DynSup

open Filter MeasureTheory
open scoped ENNReal Topology

private theorem depthRatio_exists (b : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ Q : ℕ, IsDepthRatio b θ Q := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((b : ℝ) ^ 2 / θ)
  let Q := 2 * (k + 1)
  have hQ : k + 1 ≤ Q := by dsimp [Q]; omega
  have hQcast : (k : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  refine ⟨Q, hθ, by dsimp [Q]; omega, ⟨k + 1, by dsimp [Q]; omega⟩, ?_⟩
  nlinarith only [hk, hQcast, sq_nonneg ((Q : ℝ) - 1), Nat.cast_nonneg (α := ℝ) k]

private theorem tuned_spin_moments (he : FlowExports.Stmt) (hm : TunedMass.Stmt) (ht : TunedTori.Stmt) :
    ∃ D : TunedSetup, ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∃ mass : ℕ → ℝ,
        ConvergesLocallyWithMoments
          (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (mass M) g)) (criticalLaw g) ∧
        ∀ M, 1 ≤ M → SubGaussianMoments D.b D.Q M C (mass M) g M := by
  classical
  obtain ⟨K₀, _, he⟩ := he
  unfold TunedTori.Stmt TunedSetup.Eventually at ht
  unfold TunedMass.Stmt at hm
  obtain ⟨ϱ, hm⟩ := hm.exists
  obtain ⟨κ, ht, hm⟩ := (ht.and hm).exists
  obtain ⟨δ, hm⟩ := hm.exists
  obtain ⟨Λ, hm⟩ := hm.exists
  obtain ⟨ϱ', he, hm⟩ := (he.and hm).exists
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (3 : ℕ)).and (ht.and (he.and hm)))
  let b := 2 * b₀ + 1
  have ho : Odd b := ⟨b₀, rfl⟩
  obtain ⟨hb, ht, he, hm⟩ := hb₀ b (by dsimp [b]; omega)
  have hbp : 0 < b := by omega
  let : NeZero b := ⟨hbp.ne'⟩
  have htpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, hθ, ht, he, hm⟩ := (htpos.and ((ht hbp ho).and ((he ho).and (hm ho)))).exists
  obtain ⟨Λ', hm⟩ := hm.exists
  obtain ⟨ς, hm⟩ := hm.exists
  obtain ⟨Q, hQ⟩ := depthRatio_exists b hθ
  let : NeZero Q := ⟨hQ.2.1.ne'⟩
  obtain ⟨K, c, _, Cw, _, hm⟩ := (hm Q hQ).exists
  obtain ⟨Cb, ht, he, hm⟩ := ((ht Q hQ.2.1 hQ).and ((he Q hQ).and hm)).exists
  obtain ⟨K', ht, he, hm⟩ := (ht.and (he.and hm)).exists
  obtain ⟨C, hC, he⟩ := he
  let D : TunedSetup := ⟨κ, b, θ, Q, Cb, K', hbp, hQ.2.1⟩
  refine ⟨D, C, hC, ?_⟩
  filter_upwards [ht, he, hm] with g htg heg hmg
  have hlast (M : ℕ) (hM : 1 ≤ M) : ∃! mass, IsTunedMass b Q M θ g Cb K' mass :=
    (hmg M (Stop.last b θ M hM hb ho hθ)).1
  let mass : ℕ → ℝ := fun M => if hM : 1 ≤ M then (hlast M hM).exists.choose else 0
  have hmass (M : ℕ) (hM : 1 ≤ M) : IsTunedMass b Q M θ g Cb K' (mass M) := by
    simpa only [mass, dite_eq_left hM] using (hlast M hM).exists.choose_spec
  refine ⟨mass, (htg mass hmass).2, ?_⟩
  intro M hM
  let s := Stop.last b θ M hM hb ho hθ
  obtain ⟨α, β, hα, hβ, hc, _⟩ := (hmg M s).2 (mass M) (hmass M hM)
  obtain ⟨ν, r, gc, hc⟩ := hc.exists_isFlowCoords
  have hs : IsFlowCoords b Q M θ g s.sched s.n {mass M} ν r gc := by
    intro m hmn l hl
    have e : l = mass M := hl
    subst l
    exact hc m hmn _ ⟨hα, hβ⟩
  exact (heg M s (mass M) (hmass M hM) ν r gc hs 0 (Nat.zero_le _)).2.2.1

private theorem transfer_moment {D : TunedSetup} {C g : ℝ} (hC : 0 < C) {mass : ℕ → ℝ}
    (hc : ConvergesLocallyWithMoments
      (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (mass M) g)) (criticalLaw g))
    (hm : ∀ M, 1 ≤ M → SubGaussianMoments D.b D.Q M C (mass M) g M)
    (n : ℕ) (hn : 2 ≤ n) (x : Site) :
    (∫⁻ φ, ENNReal.ofReal (|φ x| ^ n) ∂criticalLaw g) ≤
      ENNReal.ofReal ((C * Real.sqrt n) ^ n) := by
  classical
  let s : Finset Site := {x}
  let ix : s := ⟨x, Finset.mem_singleton_self x⟩
  let F : (s → ℝ) → ℝ := fun z => |z ix| ^ n
  have hp : PolyBounded F := by
    refine ⟨1, n, fun z => ?_⟩
    rw [one_mul, abs_of_nonneg (by dsimp [F]; positivity)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have h := Finset.single_le_sum (f := fun i : s => |z i|)
      (fun i _ => abs_nonneg (z i)) (Finset.mem_univ ix)
    linarith
  obtain ⟨hI, _, hlim⟩ := hc s F (by dsimp [F]; fun_prop) hp
  change Integrable (fun φ => |φ x| ^ n) (criticalLaw g) at hI
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he (y : ℝ) : ‖y‖ₑ ^ (n : ℝ) = ENNReal.ofReal (|y| ^ n) := by
    rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
  have hlim_bound : (∫ φ, |φ x| ^ n ∂criticalLaw g) ≤ (C * Real.sqrt n) ^ n := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    let μ := torusGibbs (D.side M) (mass M) g
    let y : TorusSite (D.side M) := fun k => (x k : ZMod (D.side M))
    change (∫ φ, |φ x| ^ n ∂torusLaw (D.side M) μ) ≤ _
    have hpz : Measurable (periodize (D.side M)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hfx : Measurable (fun φ : Field => |φ x| ^ n) :=
      ((continuous_apply x).abs.pow n).measurable
    rw [torusLaw, integral_map hpz.aemeasurable hfx.aestronglyMeasurable]
    change (∫ φ, |φ y| ^ n ∂μ) ≤ _
    have hb := ENNReal.rpow_le_rpow ((hm M hM n hnR).2 y) (by positivity : 0 ≤ (n : ℝ))
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0),
      ENNReal.rpow_one, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity)] at hb
    simp_rw [he] at hb
    have hy : Continuous (fun φ : TorusField (D.side M) => |φ y| ^ n) :=
      (continuous_apply y).abs.pow n
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
      hy.measurable.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal hlim_bound

/-- At small coupling the critical law has uniform moments of every integer order at least two. -/
public theorem critical_site_moments (he : FlowExports.Stmt) (hm : TunedMass.Stmt) (ht : TunedTori.Stmt) :
    ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (n : ℕ), 2 ≤ n → ∀ x : Site,
      (∫⁻ φ, ENNReal.ofReal (|φ x| ^ n) ∂criticalLaw g) ≤
        ENNReal.ofReal ((C * Real.sqrt n) ^ n) := by
  obtain ⟨D, C, hC, h⟩ := tuned_spin_moments he hm ht
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with g hg
  obtain ⟨mass, hc, hm⟩ := hg
  exact fun n hn x => transfer_moment hC hc hm n hn x

end Phi44.Proofs.DynSup
