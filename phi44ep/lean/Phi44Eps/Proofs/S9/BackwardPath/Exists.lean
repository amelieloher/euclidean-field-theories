module

public import Phi44Eps.Proofs.S9.BackwardPath.System
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S9.BackwardPath.Blend
import Phi44Eps.Proofs.S9.BackwardPath.HeatJet
import Phi44Eps.Proofs.S9.BackwardPath.LawBounds
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Phi44Eps.Proofs.S9.PathPosed.Systems

/-!
# The systems of the two situations have the properties `IsSystem`

For the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3202–3222). If `∑_y G_t(0,y) e^{c|y|/t} ≤ (1 + 10⁻³)/d_t` at all lengths `t = N_i u`, `u ∈ [R₀,R]`, then the rate of the kernel `L_u/u` is `(α + 1/100)/u`, in both situations and with the same
constants. The kernel on `ℝ³` is `Q_u` itself in situation (a), and the interpolation of `Q_u` in situation (b).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

open PathPosed

theorem IsRate.mono {X Y : Type} {pos : X → Space} {η : Y → Space} {c β β' a b : ℝ} {L : ℝ → X → Y → ℝ≥0∞} (h : IsRate pos η c β a b L) (ha : 0 < a) (hβ : β ≤ β') : IsRate pos η c β' a b L :=
  fun u hu x => (h u hu x).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hβ (ha.trans_le hu.1).le))

/-- The bound for the two-point function of a law at the length `t`. -/
@[expose] def HasMass (ε c : ℝ) (g : ℝ≥0∞) (lam t : ℝ) : Prop :=
  ∑' y, ENNReal.ofReal (twoPoint (cutLaw ε g lam t 0) y) * ENNReal.ofReal (Real.exp (c * siteNorm y / t)) ≤ ENNReal.ofReal ((1 + 1 / 1000) / cutMass ε t)

private theorem rate_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : alphaExp ε * (1 + 1 / 1000) * (1 + 1 / 1000) ≤ alphaExp ε + 1 / 100 := by
  have h : alphaExp ε ≤ 8 / 5 := by unfold alphaExp; linarith [hε.2]
  nlinarith

/-! ### Situation (a) -/

private theorem isLattices_two {N : Fin 2 → ℝ} (hN : ∀ i, 1 ≤ N i) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) :
    IsLattices N (fun i ξ => N i • (O i).symm ξ) fun j : Fin 2 × Site => O j.1 (scaledSite (N j.1) j.2) := by
  refine ⟨hN, fun i ξ z => ?_⟩
  have h0 := one_pos.trans_le (hN i)
  have h1 : ξ - O i (scaledSite (N i) z) = O i ((N i)⁻¹ • (N i • (O i).symm ξ - siteToSpace z)) := by
    rw [smul_sub, inv_smul_smul₀ h0.ne', map_sub, LinearIsometryEquiv.apply_symm_apply, scaledSite]
  dsimp only
  rw [h1, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_mul_eq_div]

private theorem jet_two {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {u : ℝ} (hu : 0 < u) (p : Fin 2 × Site → Space) (ξ : Space) (j : Fin 2 × Site) {k : ℕ} (hk : k ≤ 2) {C₀ : ℝ} (hC : 4 * Real.exp 5 ≤ C₀) :
    ContDiff ℝ 2 (fun ξ => cutDensity ε u (ξ - p j) / 2 / u) ∧
      ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun ξ => cutDensity ε u (ξ - p j) / 2 / u) ξ‖ ≤ ENNReal.ofReal (u⁻¹ ^ k) * envelope p ε C₀ u ξ j := by
  have hd := cutMass_pos' hε hu
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have hα' : alphaExp ε ≤ 2 := by unfold alphaExp; linarith [hε.2]
  have e1 : (fun ξ => cutDensity ε u (ξ - p j) / 2 / u) = (alphaExp ε * cutMass ε u / 2 / u) • fun ξ => spaceHeatKernel u (ξ - p j) := by
    funext ξ
    simp only [cutDensity, Pi.smul_apply, smul_eq_mul]
    ring
  have hs : ContDiff ℝ 2 fun ξ => spaceHeatKernel u (ξ - p j) := (contDiff_heat u).comp (contDiff_id.sub contDiff_const)
  rw [e1]
  refine ⟨contDiff_const.smul hs, ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hs.of_le (by exact_mod_cast hk)).contDiffAt, norm_smul, Real.norm_of_nonneg (by positivity), iteratedFDeriv_comp_sub, envelope, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ alphaExp ε * cutMass ε u / 2 / u * (u⁻¹ ^ k * (4 * Real.exp 5 * (u ^ 3)⁻¹ * Real.exp (-(‖ξ - p j‖ / u)))) := mul_le_mul_of_nonneg_left (jet_heat hu _ hk) (by positivity)
    _ ≤ 2 * cutMass ε u / 2 / u * (u⁻¹ ^ k * (C₀ * (u ^ 3)⁻¹ * Real.exp (-(‖ξ - p j‖ / u)))) := by gcongr
    _ = _ := by ring

/-! ### Situation (b) -/

private theorem isLattices_one : IsLattices (I := Unit) (fun _ => 1) (fun _ ξ => ξ) fun j : Unit × Site => siteToSpace j.2 :=
  ⟨fun _ => le_rfl, fun _ ξ z => by simp⟩

private theorem iteratedLatticeDiff_shift (dirs : List (Fin 3)) (s : ℝ) (f : Field) (z x : Site) : iteratedLatticeDiff dirs (fun w => s * f (w - z)) x = s * iteratedLatticeDiff dirs f (x - z) := by
  induction dirs generalizing x with
  | nil => rfl
  | cons i l ih =>
    change iteratedLatticeDiff l _ (x + Pi.single i 1) - iteratedLatticeDiff l _ x = s * (iteratedLatticeDiff l f (x - z + Pi.single i 1) - iteratedLatticeDiff l f (x - z))
    rw [ih, ih, show x + Pi.single i 1 - z = x - z + Pi.single i 1 by abel]
    ring

private theorem exists_jet_one : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ C₀, C₁ ≤ C₀ → ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ u : ℝ, 1 ≤ u → ∀ (ξ : Space) (j : Unit × Site), ∀ k ≤ 2,
    ENNReal.ofReal ‖iteratedFDeriv ℝ k (blend 0 fun w => flowKernel ε u (w - j.2) / u) ξ‖ ≤ ENNReal.ofReal (u⁻¹ ^ k) * envelope (fun j : Unit × Site => siteToSpace j.2) ε C₀ u ξ j := by
  obtain ⟨M, hM, h⟩ := exists_jet_blend_le
  choose K hK using fun k : ℕ => heatKernelBounds.1 k 1 one_pos
  set S := |K 0| + |K 1| + |K 2| with hS
  have hS0 : 0 ≤ S := by positivity
  have hKS (k : ℕ) (hk : k ≤ 2) : K k ≤ S := by
    have h0 := abs_nonneg (K 0)
    have h1 := abs_nonneg (K 1)
    have h2 := abs_nonneg (K 2)
    interval_cases k
    · linarith [le_abs_self (K 0)]
    · linarith [le_abs_self (K 1)]
    · linarith [le_abs_self (K 2)]
  refine ⟨M * (2 * (S * Real.exp 4)), by positivity, fun C₀ hC₀ ε hε u hu ξ j k hk => ?_⟩
  have hu0 := one_pos.trans_le hu
  have hd := cutMass_pos' hε hu0
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have hα' : alphaExp ε ≤ 2 := by unfold alphaExp; linarith [hε.2]
  set s := alphaExp ε * cutMass ε u / u with hs
  have hs0 : 0 ≤ s := by positivity
  set A := s * (S * (u⁻¹ ^ k * (u ^ 3)⁻¹) * (Real.exp 4 * Real.exp (-(‖ξ - siteToSpace j.2‖ / u)))) with hA
  have e1 : (fun w => flowKernel ε u (w - j.2) / u) = fun w => s * heatKernel (u ^ 2) (w - j.2) := by
    funext w
    rw [flowKernel, smoothingKernel, hs]
    ring
  have h1 := h (fun w => flowKernel ε u (w - j.2) / u) hk ξ A fun i x hx => by
    rw [e1, iteratedLatticeDiff_shift, abs_mul, abs_of_nonneg hs0]
    refine mul_le_mul_of_nonneg_left ((hK k (u ^ 2) (one_le_pow₀ hu) (x - j.2) (List.ofFn i) (List.length_ofFn)).trans ?_) hs0
    have e2 : (u ^ 2) ^ (-((3 + (k : ℝ)) / 2)) = u⁻¹ ^ k * (u ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le, inv_pow, ← mul_inv, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_neg hu0.le]
      congr 1
      push_cast
      ring
    rw [e2, Real.sqrt_sq hu0.le, one_mul, ← Real.exp_add]
    refine mul_le_mul (mul_le_mul_of_nonneg_right (hKS k hk) (by positivity)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have h2 : ‖ξ - siteToSpace j.2‖ ≤ 4 + siteNorm (x - j.2) := by
      rw [siteNorm, PathPosed.siteToSpace_sub]
      have := norm_sub_le_norm_sub_add_norm_sub ξ (siteToSpace x) (siteToSpace j.2)
      rw [norm_sub_rev ξ (siteToSpace x)] at this
      linarith
    have h3 : ‖ξ - siteToSpace j.2‖ / u ≤ (4 + siteNorm (x - j.2)) / u := div_le_div_of_nonneg_right h2 hu0.le
    have h4 : 4 / u ≤ 4 := div_le_self (by norm_num) hu
    rw [add_div] at h3
    linarith
  rw [envelope, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  calc M * A = M * (alphaExp ε * (S * Real.exp 4)) * (u⁻¹ ^ k * (cutMass ε u * (u ^ 3)⁻¹ * Real.exp (-(‖ξ - siteToSpace j.2‖ / u)) / u)) := by rw [hA, hs]; ring
    _ ≤ C₀ * (u⁻¹ ^ k * (cutMass ε u * (u ^ 3)⁻¹ * Real.exp (-(‖ξ - siteToSpace j.2‖ / u)) / u)) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hC₀) (by positivity)
        gcongr
    _ = _ := by ring

/-! ### The systems -/

/-- **The systems of the two situations**, with common constants. -/
theorem exists_systems : ∃ c₀ > (0 : ℝ), ∃ T ≥ (1 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∃ C' > (0 : ℝ), ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ R₀ R : ℝ, 0 < R₀ → R₀ ≤ R →
    (∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space), (∀ i, 1 ≤ N i) → (∀ i, IsFerroParam (g i) (-lam i)) → (∀ i, T ≤ N i * R₀) →
      (∀ i, ∀ u ∈ Icc R₀ R, cutSusceptibility ε (g i) (lam i) (N i * u) < ⊤) → (∀ i, ∀ u ∈ Icc R₀ R, HasMass ε c (g i) (lam i) (N i * u)) →
      ∃ (p : Fin 2 × Site → Space) (ρ : Fin 2 × Site → Space) (κ : Fin 2 → ℝ) (q : ℝ → Space → Fin 2 × Site → ℝ) (qb : Space → Fin 2 × Site → ℝ≥0∞) (Gb : Fin 2 → Site → ℝ≥0∞) (m : Fin 2 → ℝ → Field → Site → ℝ)
        (cv : Fin 2 → ℝ → Field → Site → Site → ℝ) (G : ℝ → Fin 2 → Site → ℝ≥0∞) (Q : ℝ → Space → Fin 2 × Site → ℝ),
        IsSystem (twoLawBackwardSystem ε N g lam O) ε c (alphaExp ε + 1 / 100) C' R₀ R C₀ p ρ κ q qb Gb m cv G Q) ∧
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → T ≤ R₀ → (∀ u ∈ Icc R₀ R, cutSusceptibility ε g lam u < ⊤) → (∀ u ∈ Icc R₀ R, HasMass ε c g lam u) →
      ∃ (p : Unit × Site → Space) (ρ : Unit × Site → Site) (κ : Unit → ℝ) (q : ℝ → Site → Unit × Site → ℝ) (qb : Site → Unit × Site → ℝ≥0∞) (Gb : Unit → Site → ℝ≥0∞) (m : Unit → ℝ → Field → Site → ℝ)
        (cv : Unit → ℝ → Field → Site → Site → ℝ) (G : ℝ → Unit → Site → ℝ≥0∞) (Q : ℝ → Space → Unit × Site → ℝ),
        IsSystem (latticeBackwardSystem ε g lam) ε c (alphaExp ε + 1 / 100) C' R₀ R C₀ p ρ κ q qb Gb m cv G Q := by
  obtain ⟨c₁, hc₁, T, hT, hcut⟩ := exists_tsum_cutDensity_le (η := 1 / 1000) (by norm_num)
  obtain ⟨c₂, hc₂, hflow⟩ := exists_tsum_flowKernel_le (η := 1 / 1000) (by norm_num)
  obtain ⟨Ce, hCe, henv⟩ := exists_tsum_envelope_le
  obtain ⟨C₁, hC₁, hjet⟩ := exists_jet_one
  set C₀ := C₁ + 4 * Real.exp 5 with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨min (min c₁ c₂) (1 / 2), by positivity, T, hT, C₀, hC₀.le, 4 * (C₀ * Ce), by positivity, fun c hc hcc ε hε R₀ R hR₀ hR => ⟨?_, ?_⟩⟩
  · intro N g lam O hN hg hTN hχ hmass
    have hN0 (i : Fin 2) : 0 < N i := one_pos.trans_le (hN i)
    have hL := isLattices_two hN O
    choose Gb hGb using fun i => exists_isMeanFamily hε (hg i) (hN0 i) hR₀ hR (hχ i)
    obtain ⟨C, hC, hq⟩ := exists_cutDensity_le ε hR₀ hR
    have hTu (i : Fin 2) {u : ℝ} (hu : u ∈ Icc R₀ R) : T ≤ N i * u := (hTN i).trans (mul_le_mul_of_nonneg_left hu.1 (hN0 i).le)
    refine ⟨fun j => O j.1 (scaledSite (N j.1) j.2), fun j => O j.1 (scaledSite (N j.1) j.2), fun i => N i ^ (-((3 + alphaExp ε) / 2)), fun u x j => cutDensity ε u (x - O j.1 (scaledSite (N j.1) j.2)) / 2 / u, _, Gb,
      fun i u h => fieldMean (cutLaw ε (g i) (lam i) (N i * u) h), fun i u h => fieldCov (cutLaw ε (g i) (lam i) (N i * u) h), fun u i y => ENNReal.ofReal (twoPoint (cutLaw ε (g i) (lam i) (N i * u) 0) y),
      fun u ξ j => cutDensity ε u (ξ - O j.1 (scaledSite (N j.1) j.2)) / 2 / u,
      ⟨isDriftData_of_exp (pos := fun x => x) hGb (E := fun i => (N i)⁻¹) (fun i => inv_nonneg.2 (hN0 i).le) (fun i y => ?_) hC (s := fun i => 1 / R * (N i)⁻¹)
        (fun i => by have := hN0 i; have := hR₀.trans_le hR; positivity) (η := fun i x => N i • (O i).symm x) (C := N) (fun i => (hN0 i).le) (fun i x => ?_) (fun u hu x i z => ?_) fun x j => ?_,
        fun u hu i => isMeanFamily_at hε (hg i) (hN0 i) (hR₀.trans_le hu.1) (hχ i u hu), fun u h x => ?_, fun u h v x => ?_, fun j => rfl, ?_, ?_, fun u hu x j => rfl, fun u hu j => ?_, fun u hu ξ j k hk => ?_, fun ξ j => ?_⟩⟩
    · rw [LinearIsometryEquiv.norm_map, scaledSite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hN0 i).le)]
      rfl
    · rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (hN0 i).le]
    · refine (hq u hu _).trans_eq ?_
      have h1 := hL.dist i x z
      dsimp only at h1 ⊢
      rw [h1]
      congr 3
      ring
    · exact continuousOn_cutDensity ε hR₀ _
    · change (∑ i, _) / 2 / u = ∑ i, _
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← tsum_div_const, ← tsum_div_const]
      refine tsum_congr fun z => ?_
      have h1 : unitSource ε (N i) (h ∘ O i) = lawSource (fun j : Fin 2 × Site => O j.1 (scaledSite (N j.1) j.2)) (fun i => N i ^ (-((3 + alphaExp ε) / 2))) i h := rfl
      rw [h1]
      ring
    · change (∑ i, _) / 2 / u = ∑ i, _
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← tsum_div_const, ← tsum_div_const]
      refine tsum_congr fun p => ?_
      have h1 (h : Space → ℝ) :
          unitSource ε (N i) (h ∘ O i) = lawSource (fun j : Fin 2 × Site => O j.1 (scaledSite (N j.1) j.2)) (fun i => N i ^ (-((3 + alphaExp ε) / 2))) i h := rfl
      rw [h1, h1]
      ring
    · have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
      refine (isRate_of_rows hε hL (pos := fun x : Space => x) (k := alphaExp ε * (1 + 1 / 1000) / 2) (m := 1 + 1 / 1000) hc.le (by positivity) hR₀
        (fun u hu x i => hcut c hc.le (hcc.trans ((min_le_left _ _).trans (min_le_left _ _))) ε hε hL u (hR₀.trans_le hu.1) i (hTu i hu) x) fun u hu i => hmass i u hu).mono hR₀ ?_
      have := rate_le hε
      rw [Fintype.card_fin]
      push_cast
      linarith
    · refine (isRate_of_rows hε hL (pos := fun x : Space => x) (k := C₀ * Ce) (m := 1 + 1 / 1000) hc.le (by positivity) hR₀
        (fun u hu x i => henv hL ε hε C₀ hC₀.le c (hcc.trans (min_le_right _ _)) u (hR₀.trans_le hu.1) i (hT.trans (hTu i hu)) x) fun u hu i => hmass i u hu).mono hR₀ ?_
      have : 0 < C₀ * Ce := by positivity
      rw [Fintype.card_fin]
      push_cast
      linarith
    · exact (jet_two hε (hR₀.trans_le hu.1) (fun j => O j.1 (scaledSite (N j.1) j.2)) 0 j (Nat.zero_le 2) (le_refl _)).1
    · exact (jet_two hε (hR₀.trans_le hu.1) (fun j => O j.1 (scaledSite (N j.1) j.2)) ξ j hk (by linarith)).2
    · exact continuousOn_cutDensity ε hR₀ _
  · intro g lam hg hTR hχ hmass
    have hL := isLattices_one
    have h1R : 1 ≤ R₀ := hT.trans hTR
    obtain ⟨Gb, hGb⟩ := exists_isMeanFamily hε hg one_pos hR₀ hR (by simpa only [one_mul] using hχ)
    obtain ⟨C, hC, hq⟩ := exists_flowKernel_le ε hR₀ hR
    have hsrc (h : Field) : lawSource (fun j : Unit × Site => j.2) (fun _ => (1 : ℝ)) () h = h := by
      funext y
      simp [lawSource]
    have hpos (x : Site) : ‖siteToSpace x‖ ≤ 1 * ‖siteToSpace x‖ := (one_mul _).ge
    have hone : (fun i : Unit => (fun _ : Unit => (1 : ℝ)) i ^ (-((3 + alphaExp ε) / 2))) = fun _ => 1 := funext fun _ => Real.one_rpow _
    have hmass' : ∀ u ∈ Icc R₀ R, ∀ _i : Unit, ∑' y, ENNReal.ofReal (twoPoint (cutLaw ε g lam (1 * u) 0) y) * ENNReal.ofReal (Real.exp (c * siteNorm y / (1 * u))) ≤ ENNReal.ofReal ((1 + 1 / 1000) / cutMass ε (1 * u)) := by
      intro u hu _
      rw [one_mul]
      exact hmass u hu
    refine ⟨fun j => siteToSpace j.2, fun j => j.2, fun _ => 1, fun u x j => flowKernel ε u (x - j.2) / u, _, fun _ => Gb,
      fun _ u h => fieldMean (cutLaw ε g lam (1 * u) h), fun _ u h => fieldCov (cutLaw ε g lam (1 * u) h), fun u _ y => ENNReal.ofReal (twoPoint (cutLaw ε g lam (1 * u) 0) y),
      fun u ξ j => blend 0 (fun w => flowKernel ε u (w - j.2) / u) ξ,
      ⟨isDriftData_of_exp (I := Unit) (pos := siteToSpace) (ρ := fun j => j.2) (q := fun u x j => flowKernel ε u (x - j.2) / u) (fun _ => hGb) (E := fun _ => 1)
        (fun _ => zero_le_one) (fun _ y => hpos y) hC (s := fun _ => 1 / (R + 1)) (fun _ => by have := hR₀.trans_le hR; positivity) (η := fun _ => siteToSpace) (C := fun _ => 1) (fun _ => zero_le_one)
        (fun _ x => hpos x) (fun u hu x _ z => by rw [← PathPosed.siteToSpace_sub]; exact hq u hu _) fun x j => continuousOn_flowKernel ε hR₀ _,
        fun u hu _ => isMeanFamily_at hε hg one_pos (hR₀.trans_le hu.1) (by rw [one_mul]; exact hχ u hu), fun u h x => ?_, fun u h v x => ?_, fun j => rfl, ?_, ?_, fun u hu x j => blend_site _ x, fun u hu j => ?_, fun u hu ξ j k hk => ?_, fun ξ j => ?_⟩⟩
    · change (∑' y, flowKernel ε u (x - y) * fieldMean (cutLaw ε g lam u h) y) / u = ∑ i : Unit, _
      rw [Finset.univ_unique, Finset.sum_singleton, ← tsum_div_const]
      refine tsum_congr fun y => ?_
      rw [show (default : Unit) = () from rfl, hsrc, one_mul]
      dsimp only
      rw [one_mul]
      ring
    · change (∑' p : Site × Site, flowKernel ε u (x - p.1) * fieldCov (cutLaw ε g lam u h) p.1 p.2 * v p.2) / u = ∑ i : Unit, _
      rw [Finset.univ_unique, Finset.sum_singleton, ← tsum_div_const]
      refine tsum_congr fun p => ?_
      rw [show (default : Unit) = () from rfl, hsrc, hsrc, one_mul]
      dsimp only
      rw [one_mul]
      ring
    · have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
      have h := isRate_of_rows hε hL (pos := siteToSpace) (c := c) (q := fun u x j => ENNReal.ofReal |flowKernel ε u (x - j.2) / u|) (k := alphaExp ε * (1 + 1 / 1000)) (m := 1 + 1 / 1000) hc.le (by positivity) hR₀
        (fun u hu x _ => by
          simpa only [one_pow, one_mul] using hflow c hc.le (hcc.trans ((min_le_left _ _).trans (min_le_right _ _))) ε hε u (h1R.trans hu.1) x) hmass'
      rw [hone] at h
      refine h.mono hR₀ ?_
      have := rate_le hε
      rw [Fintype.card_unit]
      push_cast
      linarith
    · have h := isRate_of_rows hε hL (pos := fun x : Space => x) (k := C₀ * Ce) (m := 1 + 1 / 1000) hc.le (by positivity) hR₀
        (fun u hu x i => henv hL ε hε C₀ hC₀.le c (hcc.trans (min_le_right _ _)) u (hR₀.trans_le hu.1) i (by rw [one_mul]; exact h1R.trans hu.1) x) hmass'
      rw [hone] at h
      refine h.mono hR₀ ?_
      have : 0 < C₀ * Ce := by positivity
      rw [Fintype.card_unit]
      push_cast
      linarith
    · exact_mod_cast contDiff_infty.1 (blend_contDiff 0 _) 2
    · exact hjet C₀ (by linarith [Real.exp_pos 5]) ε hε u (h1R.trans hu.1) ξ j k hk
    · exact continuousOn_finsetSum _ fun w _ => (continuousOn_flowKernel ε hR₀ _).mul continuousOn_const

end Phi44Eps.Proofs.BackPath
