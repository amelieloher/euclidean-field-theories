module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.S1314.Analytic.FormSymmetry
import Phi44.Proofs.S1314.Analytic.Limit
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Analytic.Periodic
import Phi44.Proofs.S1314.Analytic.RealSymbol
import Phi44.Proofs.S1314.Analytic.Stiffness
import Phi44.Proofs.S1314.Analytic.TorusSolutions

/-!
# Lemma 13.8: analyticity

The finite-volume variational resolvents extend analytically to the common
tube of lines 4718–4721. A locally uniform subsequence identifies their
limit on the real slice by Lemma 13.7. Signed permutation invariance
passes to the limit and determines the quadratic term at the origin.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

private theorem analytic_setup_exists {A B : TunedSetup → Prop}
    (hA : TunedSetup.Eventually A) (hB : TunedSetup.Eventually B) :
    ∃ D, 1 < D.b ∧ A D ∧ B D := by
  have h : TunedSetup.Eventually (fun D => A D ∧ B D) := by
    unfold TunedSetup.Eventually at *
    filter_upwards [hA, hB] with k hkA hkB
    filter_upwards [hkA, hkB] with b hbA hbB
    intro hb ho
    filter_upwards [hbA hb ho, hbB hb ho] with θ hθA hθB
    intro Q hQ hr
    filter_upwards [hθA Q hQ hr, hθB Q hQ hr] with C hCA hCB
    exact hCA.and hCB
  unfold TunedSetup.Eventually at h
  obtain ⟨k, hk⟩ := h.exists
  obtain ⟨n, hn⟩ := eventually_atTop.mp hk
  let b := 2 * (n + 1) + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hb' : 1 < b := by dsimp [b]; omega
  have hodd : Odd b := ⟨n + 1, rfl⟩
  have hθpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, hθ, hθA⟩ := (hθpos.and (hn b (by dsimp [b]; omega) hb hodd)).exists
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  let Q := 2 * q
  have hq1 : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hQ : 0 < Q := by
    have : 0 < q := by exact_mod_cast ((zero_lt_one : (0 : ℝ) < 1).trans hq1)
    dsimp [Q]
    omega
  have hs : (q : ℝ) ≤ (Q : ℝ) ^ 2 := by
    push_cast [Q]
    nlinarith
  have hr : IsDepthRatio b θ Q :=
    ⟨hθ, hQ, ⟨q, two_mul q⟩, ((le_max_right _ _).trans_lt hq).le.trans hs⟩
  obtain ⟨C, hC⟩ := (hθA Q hQ hr).exists
  obtain ⟨K, hK⟩ := hC.exists
  exact ⟨⟨k, b, θ, Q, C, K, hb, hQ⟩, hb', hK⟩

private theorem phase_signed_BZ {L : ℕ} [NeZero L]
    (j : TorusSite L) (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) (k : Fin 4) :
    Complex.exp (Complex.I *
      (↑(if b k then -torusMomentumBZ j (σ k) else torusMomentumBZ j (σ k)) : ℂ)) =
    Complex.exp (Complex.I *
      (↑(if b k then -torusMomentum j (σ k) else torusMomentum j (σ k)) : ℂ)) := by
  have h := exp_I_torusMomentumBZ_eq j (σ k)
  split_ifs
  · simp only [Complex.ofReal_neg, mul_neg, Complex.exp_neg, h]
  · exact h

private theorem analytic_symbol_ne_zero {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : ℝ → Ω → Field) {R : ℝ} (hR : 0 < R)
    (p : Fin 4 → ℝ) (h : (R ^ 2)⁻¹ ≤ (dynSymbol φ P R p).re) :
    dynSymbol φ P R p ≠ 0 := by
  intro hz
  rw [hz, Complex.zero_re] at h
  exact (not_le_of_gt (by positivity : 0 < (R ^ 2)⁻¹)) h

/-- Lemma 13.8 (l.analytic, paper lines 4712–4725). -/
theorem analyticity_of (h1 : KernelTorus.Stmt) (h2 : KernelZ4.Stmt)
    (_h3 : KernelTunedLimit.Stmt) (h4 : InfiniteVolume.partLimits.Stmt)
    (h5 : TorusLangevinExists.Stmt) (_h6 : TunedMass.Stmt) (h7 : TunedFlowExists.Stmt) :
    Analyticity.Stmt := by
  classical
  obtain ⟨D, hb, hvol, hflow⟩ := analytic_setup_exists h4 h7
  obtain ⟨g₀, hg₀, hkernel⟩ := h2
  have hgpos : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g := self_mem_nhdsWithin
  have hgs : ∀ᶠ g : ℝ in 𝓝[>] 0, g < g₀ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨g₀, hg₀, fun _ hg => hg.2⟩
  refine ⟨1 / 4, by norm_num [Set.mem_Ioo], ?_⟩
  filter_upwards [hvol, hflow, hgpos, hgs] with g hv ht hg hgd
  obtain ⟨T⟩ := ht
  intro Ω _ P _ ξ φ hφ R hR
  have hl := hv T Ω P ξ φ hφ
  have hk := hkernel g ⟨hg, hgd⟩ Ω P ξ φ hφ
  have hne p := analytic_symbol_ne_zero P φ hR p (hl.2.1 p R hR).2.2.2.2.1
  let Ωs M := Ω × TorusField (D.side M)
  let Ps (M : ℕ) : Measure (Ωs M) := P.prod (T.gibbs M)
  let (M : ℕ) : IsProbabilityMeasure (T.gibbs M) :=
    analytic_torusGibbs_probability (D.side M) (T.lam M) g hg
  let (M : ℕ) : IsProbabilityMeasure (torusGibbs (D.side M) (T.lam M) g) :=
    analytic_torusGibbs_probability (D.side M) (T.lam M) g hg
  let (M : ℕ) : IsProbabilityMeasure (Ps M) := by dsimp [Ps]; infer_instance
  choose ξs φs hsol using fun M : ℕ =>
    exists_torus_solution_from_lattice_noise h5 P hφ.noise (D.side M) (T.lam M) g hg
  have hker M := h1 (D.side M) (T.lam M) g hg (Ωs M) (Ps M) (ξs M) (φs M) (hsol M)
  have hnform (M : ℕ) (p : Fin 4 → ℝ) (F G)
      (h : HpFormDomain (D.side M) (T.gibbs M) F G) :
      0 ≤ hpForm (D.side M) (T.gibbs M) (T.lam M) g p F G := by
    obtain ⟨_, _, hle, hpos⟩ := (hker M).2.2.2.2.1 p F G h
    exact hpos.trans hle
  let F (M : ℕ) := hpEnergyScalar (D.side M) (T.lam M) g R
  let A (p : Fin 4 → ℝ) := ((R : ℂ) ^ 2 * dynSymbol φ P R p)⁻¹
  let r := (1 / 4 : ℝ) / max R 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hgA (M : ℕ) (j : TorusSite (D.side M)) :
      F M (fun k => (torusMomentumBZ j k : ℂ)) =
        ((R : ℂ) ^ 2 * torusDynSymbol (φs M) (Ps M) R j)⁻¹ := by
    have h := (hker M).2.2.2.2.2 R hR j
    have hre : (↑(torusDynSymbol (φs M) (Ps M) R j).re : ℂ) =
        torusDynSymbol (φs M) (Ps M) R j :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using h.2.1.symm)
    have hphase := hpEnergyScalar_eq_of_phase_eq (L := D.side M) (T.lam M) g R
      (fun k => (torusMomentumBZ j k : ℂ)) (fun k => (torusMomentum j k : ℂ))
      (exp_I_torusMomentumBZ_eq j)
    change F M _ = F M _ at hphase
    rw [hphase]
    simpa only [hre] using hpEnergyScalar_eq_inv_of_isLeast (L := D.side M) (T.lam M) g hg.le hR
      (torusMomentum j) (hnform M) h.2.2.1
  have hgsymm (M : ℕ) (j : TorusSite (D.side M)) (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) :
      F M (fun k => (↑(if b k then -torusMomentumBZ j (σ k) else torusMomentumBZ j (σ k)) : ℂ)) =
      F M (fun k => (torusMomentumBZ j k : ℂ)) := by
    have hm := ((hker M).2.2.2.2.2 R hR j).2.2.1
    exact (hpEnergyScalar_eq_of_phase_eq (L := D.side M) (T.lam M) g R _ _ (phase_signed_BZ j σ b)).trans
      ((hpEnergyScalar_signedPerm_of_isLeast (L := D.side M) (T.lam M) g hg.le hR (torusMomentum j) σ b
        (hnform M) hm).trans
      (hpEnergyScalar_eq_of_phase_eq (L := D.side M) (T.lam M) g R _ _ (exp_I_torusMomentumBZ_eq j)).symm)
  have hper (p : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
      A (fun k => p k + (2 * Real.pi) * n k) = A p := by
    simp only [A, dynSymbol_add_period]
  have hgrid (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) :
      ∃ ks : ∀ M, TorusSite (D.side M), Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p) ∧
        Tendsto (fun M => F M (fun k => (torusMomentumBZ (ks M) k : ℂ))) atTop (𝓝 (A p)) := by
    obtain ⟨ks, hks⟩ := exists_torusMomentumBZ_tendsto D.side (tendsto_tunedSide_atTop D hb) hp
    have hlim := (hl.1 p hp ks hks R hR).1 Ωs Ps ξs φs (fun M _ => hsol M)
    have hc : Tendsto (fun M => (R : ℂ) ^ 2 * torusDynSymbol (φs M) (Ps M) R (ks M)) atTop
        (𝓝 ((R : ℂ) ^ 2 * dynSymbol φ P R p)) := hlim.const_mul _
    have hi := hc.inv₀ (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')) (hne p))
    exact ⟨ks, hks, by simpa only [hgA] using hi⟩
  obtain ⟨f, a, ha, hconv, hf, hfB, hreal⟩ := exists_tube_extension_of_grid_limits hr F A
    (fun M => hpEnergyScalar_analyticOnNhd (L := D.side M) (T.lam M) g hg.le hR (hnform M))
    (fun M => norm_hpEnergyScalar_le (L := D.side M) (T.lam M) g hg.le hR (hnform M))
    (fun p hp => by
      obtain ⟨ks, hq, hl'⟩ := hgrid p hp
      exact ⟨fun M => torusMomentumBZ (ks M), hq, hl'⟩)
    (fun M p n => hpEnergyScalar_eq_of_phase_eq (L := D.side M) (T.lam M) g R _ _ fun k => by
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using
        exp_I_add_period (p k : ℂ) (n k))
    hper
  have hsym (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1)
      (p : Fin 4 → ℝ) : dynSymbol φ P R (fun k => s k * p (σ k)) = dynSymbol φ P R p := by
    let b (k : Fin 4) : Bool := decide (s k = -1)
    let S (x : Fin 4 → ℝ) (k : Fin 4) := if b k then -x (σ k) else x (σ k)
    have hS (x : Fin 4 → ℝ) (k : Fin 4) : S x k = s k * x (σ k) := by
      rcases hs k with hk | hk
      · norm_num [S, b, hk]
      · simp [S, b, hk]
    have hBZ (q : Fin 4 → ℝ) (hq : q ∈ brillouinZone) : A (S q) = A q := by
      obtain ⟨ks, hks, hka⟩ := hgrid q hq
      have ht' : Tendsto (fun M k => (S (torusMomentumBZ (ks (a M))) k : ℂ)) atTop
          (𝓝 (fun k => (S q k : ℂ))) := by
        apply tendsto_pi_nhds.mpr
        intro k
        simp only [hS]
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_pi_nhds.mp (hks.comp ha.tendsto_atTop) (σ k)).const_mul (s k))
      have hm := real_mem_imTube hr (S q)
      have hel := tendsto_eval_of_locallyUniformlyOn (isOpen_imTube r) hconv hm ht'
        ((hf _ hm).continuousAt)
      rw [hreal] at hel
      exact tendsto_nhds_unique_of_eventuallyEq hel (hka.comp ha.tendsto_atTop)
        (Eventually.of_forall fun M => hgsymm (a M) (ks (a M)) σ b)
    obtain ⟨q, hq, n, hn⟩ := exists_brillouin_representative p
    have he (k : Fin 4) : S p k = S q k + (2 * Real.pi) * (↑(if b k then -n (σ k) else n (σ k) : ℤ) : ℝ) := by
      simp only [S, hn (σ k)]
      split_ifs <;> push_cast <;> ring
    have hEq : A (S p) = A p := by
      rw [funext he, hper, hBZ q hq, funext hn, hper]
    have heq := inv_injective hEq
    have hc : ((R : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')
    rw [← funext (hS p)]
    exact mul_left_cancel₀ hc heq
  have han := analyticOnNhd_symbol_of_reciprocal (dynSymbol φ P R) f hR hr hf hreal hne
  have hus : ∀ p, (↑(dynSymbol φ P R p).re : ℂ) = dynSymbol φ P R p := fun p =>
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hl.2.1 p R hR).2.2.2.1.symm)
  obtain ⟨ν, hν⟩ := exists_stiffness_limit_of_analytic_symmetry _
    (han 0 (Set.mem_univ _)) (fun σ s hs p => congrArg Complex.re (hsym σ s hs p))
  have hν' : Tendsto (fun p => (dynSymbol φ P R p - dynSymbol φ P R 0) / ((euclidNorm p : ℂ) ^ 2))
      (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 (ν : ℂ)) := by
    have hνC := Complex.continuous_ofReal.continuousAt.tendsto.comp hν
    change Tendsto (fun p => (↑(((dynSymbol φ P R p).re -
      (dynSymbol φ P R 0).re) / euclidNorm p ^ 2) : ℂ)) _ _ at hνC
    simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, hus]
      using hνC
  exact ⟨symbolWellDefined_of_stiffness_limit P φ R hk.2.1 (fun t ht' => (hk.2.2.2.1 t ht').2.1)
    (hk.2.2.2.2 R hR) (fun p => ⟨(hl.2.1 p R hR).2.1, (hl.2.1 p R hR).2.2.1⟩) hν',
    ⟨f, hf, hfB, hreal⟩, han, hsym⟩

end Phi44.Proofs
