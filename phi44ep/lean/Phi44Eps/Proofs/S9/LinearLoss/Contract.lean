module

public import Phi44Eps.Proofs.S9.LinearLoss.PathData
public import Phi44Eps.Proofs.S9.LinearLoss.Region
public import Phi44Eps.Proofs.S9.LinearLoss.Rate
import Phi44Eps.Proofs.S9.LinearLoss.Mean
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# The bound of the propagation

Paper `paper/phi44eps.tex`, Step 1 of the proof of Theorem 9.10 (e.src.prop, line 3250) and e.src.transfer. If the forcing at the lengths `r ∈ [R',R]` is bounded by functions `G_r` of the centres, then the values of `T_{ℓ,R}` at unit tests, with the
weights of the norm, are bounded by two functions `J₁`, `J₂` of the centres. The integral of `J₁` is at most `C (R'/R)^{ℓθ-3} ‖T_{ℓ,R'}‖`, that of `J₂` is at most `C ∫ (r/R)^{ℓθ-3} ‖G_r‖ dr/r`. In the region of large amplitudes or large diameters
the first term has the additional small factor `κ` (`exists_transfer_bound`).

The integral over the centres and the integral over `r` are interchanged without a measurability in `r` (`lintegral_slow_comm_ge`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearLoss

open BackPath KernelNorm

variable {l : ℕ}

/-- `∫ (1 + diam a)^400 G(a) da₂ ⋯ da_ℓ`. -/
@[expose] noncomputable def mass (G : (Fin l → Space) → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ a, weight a * G a ∂pinnedVolume l

theorem formNorm_eq_mass (T : SourceForm l) : formNorm T = mass (formSup T) := by simp only [formNorm, mass, weight_eq]

theorem weight_invariant : Invariant (weight : (Fin l → Space) → ℝ≥0∞) := fun a x => by rw [weight_eq, weight_eq, configDiam_add]

theorem Invariant.mul {G G' : (Fin l → Space) → ℝ≥0∞} (h : Invariant G) (h' : Invariant G') : Invariant fun a => G a * G' a := fun a x => by dsimp only; rw [h a x, h' a x]

theorem half_le_pathExponent {ε : ℝ} (h : ε ≤ 1 / 5) : 1 / 2 ≤ pathExponent ε := by
  unfold pathExponent alphaExp
  linarith

/-- The function `J` of one length: `K ρ^{θℓ}` times the spread of `(1+diam)^400 G`. -/
private noncomputable def cloud (K c θ ρ : ℝ) (G : (Fin l → Space) → ℝ≥0∞) (a : Fin l → Space) : ℝ≥0∞ := ENNReal.ofReal (K * (ρ ^ θ) ^ l) * spread (c / 2) ρ (fun b => weight b * G b) a

private theorem cloud_measurable (K c θ ρ : ℝ) {G : (Fin l → Space) → ℝ≥0∞} (hG : Measurable G) : Measurable (cloud K c θ ρ G) := (measurable_spread _ _ (measurable_weight.mul hG)).const_mul _

/-- One length. -/
private theorem exists_cloud (hl : 1 ≤ l) {c : ℝ} (hc : 0 < c) (B D : ℝ) : ∃ K : ℝ, 0 < K ∧ (∀ {θ ρ : ℝ}, 0 < ρ → ∀ {G : (Fin l → Space) → ℝ≥0∞}, Measurable G → Invariant G →
      ∫⁻ a, cloud K c θ ρ G a ∂pinnedVolume l ≤ ENNReal.ofReal (K * K * ρ ^ (θ * l - 3)) * mass G) ∧
    ∀ {ε r : ℝ} {Φ : Field → (Fin l → Field) → ℝ} {G : (Fin l → Space) → ℝ≥0∞}, IsLatticeBoundedBy ε r Φ G → Measurable G → Invariant G →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Space → ℝ} {V : Ω → Fin l → Field} {ρ θ : ℝ}, 0 < ρ → ρ ≤ 1 → 1 / 2 ≤ θ → ∀ {f : Space → ℝ} {x : Space} {a : Fin l → Space},
      (∀ᵐ ω ∂P, IsC2Source (F ω) ∧ ∃ q : Fin l → Space → Space → ℝ, (∀ i b, IsUnitTest b (q i b)) ∧ (∀ i, Measurable (Function.uncurry (q i))) ∧ V ω = latticeDirection ε r (pathWeight (B * ρ ^ θ) c ρ fun i => x + a i) q) →
      (∀ i b, HasAmplitudeMoment P (fun ω => c2Amplitude (F ω) b) (40 * l) (D * (1 + ρ ^ θ * c2Amplitude f (x + a i) * (1 + ‖ρ • b - (x + a i)‖)) ^ (40 * l))) →
      ∀ {κ : ℝ}, IsGain ρ (maxAmp f fun i => x + a i) (configDiam a) κ →
      weight a * ∫⁻ ω, ENNReal.ofReal |Φ (unitSource ε r (F ω)) (V ω)| ∂P ≤ (amp f fun i => x + a i) * (ENNReal.ofReal κ * cloud K c θ ρ G a) := by
  obtain ⟨K₁, hK₁, h1⟩ := lintegral_latticeValue_le hl D
  obtain ⟨K₂, hK₂, h2⟩ := exists_weight_spread_le l hl hc
  obtain ⟨K₃, hK₃, h3⟩ := exists_lintegral_spread_le l hl (half_pos hc)
  set K := K₁ * |B| ^ l * K₂ + K₃ + 1 with hK
  have hKp : 0 < K := by positivity
  refine ⟨K, hKp, ?_, ?_⟩
  · intro θ ρ hρ G hG hi
    have h4 : 0 < ρ ^ θ := Real.rpow_pos_of_pos hρ _
    simp only [cloud]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h3 ρ hρ _ (measurable_weight.mul hG) (weight_invariant.mul hi)) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h5 : ρ ^ (θ * l - 3) = (ρ ^ θ) ^ l * (ρ ^ 3)⁻¹ := by
      rw [Real.rpow_sub hρ, Real.rpow_mul hρ.le, Real.rpow_natCast, div_eq_mul_inv]
      congr 2
      exact_mod_cast Real.rpow_natCast ρ 3
    rw [h5]
    have h6 : K₃ ≤ K := by have : 0 ≤ K₁ * |B| ^ l * K₂ := by positivity
                           linarith
    calc _ = K * K₃ * ((ρ ^ θ) ^ l * (ρ ^ 3)⁻¹) := by ring
      _ ≤ K * K * ((ρ ^ θ) ^ l * (ρ ^ 3)⁻¹) := by gcongr
  · intro ε r Φ G hΦ hG hi Ω _ P F V ρ θ hρ hρ1 hθ f x a hV hmom κ hκ
    have h4 : 0 < ρ ^ θ := Real.rpow_pos_of_pos hρ _
    have hv := maxAmp_nonneg f fun i => x + a i
    set v := maxAmp f fun i => x + a i with hvdef
    have hκ0 : 0 ≤ κ := by
      rcases hκ with h | ⟨w, hw, h, -⟩
      · linarith
      · exact (add_nonneg (by positivity) (inv_nonneg.2 (by linarith))).trans h
    have h5 := h1 hΦ hG hc hρ h4.le hV hmom
    have h6 := h2 ρ θ v κ x a G hρ hρ1 hθ hv hκ
    have hsp : spread (c / 2) ρ (fun b => weight b * G b) (fun i => x + a i) = spread (c / 2) ρ (fun b => weight b * G b) a := by
      simp only [add_comm x]
      exact spread_shift hρ (weight_invariant.mul hi) a x
    rw [hsp] at h6
    set J := ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - (x + a i)‖) ^ (40 * l)) * tail c (ρ • b i - (x + a i))) * G b
    set S := spread (c / 2) ρ (fun b => weight b * G b) a with hS
    have h7 : ENNReal.ofReal ((1 + ρ ^ θ * v) ^ (40 * l)) = (amp f fun i => x + a i) * ENNReal.ofReal (((1 + ρ ^ θ * v) / (1 + v)) ^ (40 * l)) := by
      rw [amp, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← hvdef, mul_div_cancel₀ _ (by positivity : (1 : ℝ) + v ≠ 0)]
    calc _ ≤ weight a * (ENNReal.ofReal (K₁ * |B * ρ ^ θ| ^ l) * ENNReal.ofReal ((1 + ρ ^ θ * v) ^ (40 * l)) * J) := mul_le_mul_right h5 _
      _ = (amp f fun i => x + a i) * (ENNReal.ofReal (K₁ * |B * ρ ^ θ| ^ l) * (weight a * ENNReal.ofReal (((1 + ρ ^ θ * v) / (1 + v)) ^ (40 * l)) * J)) := by rw [h7]; ring
      _ ≤ (amp f fun i => x + a i) * (ENNReal.ofReal (K₁ * |B * ρ ^ θ| ^ l) * (ENNReal.ofReal (K₂ * κ) * S)) := mul_le_mul_right (mul_le_mul_right h6 _) _
      _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [cloud, ← hS, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ0]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [abs_mul, abs_of_pos h4, mul_pow]
        calc _ = K₁ * |B| ^ l * K₂ * (κ * (ρ ^ θ) ^ l) := by ring
          _ ≤ K * (κ * (ρ ^ θ) ^ l) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring

/-- The transfer formula as a nonnegative estimate, including the loss. -/
private theorem value_le_lintegral {R' R : ℝ} (hR : R' ≤ R) {κ : ℝ → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {value : ℝ} {X : Ω → ℝ}
    {Y : ℝ → Ω → ℝ} (h : IsTransfer R' R κ P value X Y) :
    ENNReal.ofReal |value| ≤ ENNReal.ofReal (lossFactor κ R' R) * ∫⁻ ω, ENNReal.ofReal |X ω| ∂P
      + ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal |r⁻¹| *
        (ENNReal.ofReal (lossFactor κ r R) * ∫⁻ ω, ENNReal.ofReal |Y r ω| ∂P) := by
  have hpos (r : ℝ) : 0 ≤ lossFactor κ r R := (Real.exp_pos _).le
  rw [h.eq]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · rw [abs_mul, abs_of_nonneg (hpos _), ENNReal.ofReal_mul (hpos _)]
    simp only [← Real.enorm_eq_ofReal_abs]
    exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
  · rw [intervalIntegral.integral_of_le hR]
    simp only [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun r => ?_)
    rw [div_eq_inv_mul, enorm_mul, enorm_mul, Real.enorm_eq_ofReal_abs (lossFactor κ r R), abs_of_nonneg (hpos r)]
    exact mul_le_mul_right (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _) _

/-- The propagation with an additional rate `k` from the loss. -/
theorem exists_transfer_bound (hl : 1 ≤ l) (hl4 : l ≤ 4) {c : ℝ} (hc : 0 < c)
    (B : ℝ) (D : ℕ → ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {κ : ℝ → ℝ} {T S : ℝ → SourceJet}
      {R' R k : ℝ}, ε ≤ 1 / 5 → 0 < R' → R' ≤ R →
    HasLossTransfer ε g lam κ T S c B D R' R →
    (∀ r ∈ Set.Icc R' R, lossFactor κ r R ≤ (r / R) ^ k) →
    ∀ {G₀ : (Fin l → Space) → ℝ≥0∞} {G : ℝ → (Fin l → Space) → ℝ≥0∞},
    Measurable G₀ → Invariant G₀ → (∀ r ∈ Set.Icc R' R, Measurable (G r) ∧ Invariant (G r)) →
    IsLatticeBoundedBy ε R' (jetSeries (T R')) G₀ →
    (∀ r ∈ Set.Icc R' R, IsLatticeBoundedBy ε r (fun h (v : Fin l → Field) =>
      jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) h v + jetSeries (S r) h v) (G r)) →
    ∃ J₁ J₂ : (Fin l → Space) → ℝ≥0∞, Measurable J₁ ∧
      ∫⁻ a, J₁ a ∂pinnedVolume l ≤ ENNReal.ofReal (K * (R' / R) ^ (pathExponent ε * l - 3 + k)) * mass G₀ ∧
      ∫⁻ a, J₂ a ∂pinnedVolume l ≤ ENNReal.ofReal K * ∫⁻ r in Set.Ioc R' R,
        ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ (pathExponent ε * l - 3 + k)) * mass (G r)) ∧
      ∀ (f : Space → ℝ) (x : Space) (a : Fin l → Space) (t : Fin l → Space → ℝ) (η : ℝ),
        IsC2Source f → (∀ i, IsUnitTest (x + a i) (t i)) →
        IsGain (R' / R) (maxAmp f fun i => x + a i) (configDiam a) η →
        weight a * ENNReal.ofReal |jetForm ε R (T R) l f t| ≤
          (amp f fun i => x + a i) * (ENNReal.ofReal η * J₁ a + J₂ a) := by
  obtain ⟨K, hK, hA, hV⟩ := exists_cloud hl hc B (D (40 * l))
  set E : ℝ := Real.exp (c / 2) ^ l with hE
  have hE1 : 1 ≤ E := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hE2 : ENNReal.ofReal (Real.exp (c / 2)) ^ l = ENNReal.ofReal E := (ENNReal.ofReal_pow (Real.exp_pos _).le _).symm
  refine ⟨E * E * (K * K), by positivity, ?_⟩
  intro ε g lam κ T S R' R k hε hR' hR HT hLoss G₀ G hG₀ hi₀ hG hb₀ hb
  have hR0 := hR'.trans_le hR
  have hθ := half_le_pathExponent hε
  set θ := pathExponent ε with hθdef
  have hρ (r : ℝ) (hr : r ∈ Set.Icc R' R) : 0 < r / R ∧ r / R ≤ 1 :=
    ⟨div_pos (hR'.trans_le hr.1) hR0, (div_le_one hR0).2 hr.2⟩
  have hsub {r : ℝ} (hr : r ∈ Set.Ioc R' R) : r ∈ Set.Icc R' R := Set.Ioc_subset_Icc_self hr
  let J (r : ℝ) (G' : (Fin l → Space) → ℝ≥0∞) (a : Fin l → Space) :=
    ENNReal.ofReal ((r / R) ^ k) * cloud K c θ (r / R) G' a
  have hJ (r : ℝ) (hr : r ∈ Set.Icc R' R) {G' : (Fin l → Space) → ℝ≥0∞}
      (hm : Measurable G') (hi : Invariant G') :
      ∫⁻ a, J r G' a ∂pinnedVolume l ≤ ENNReal.ofReal (K * K * (r / R) ^ (θ * l - 3 + k)) * mass G' := by
    dsimp only [J]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hA (hρ r hr).1 hm hi) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hρ r hr).1.le _), Real.rpow_add (hρ r hr).1]
    ring_nf
  refine ⟨J R' G₀, fun a => ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal |r⁻¹| * J r (G r) a,
    (cloud_measurable _ _ _ _ hG₀).const_mul _, ?_, ?_, ?_⟩
  · refine (hJ R' ⟨le_rfl, hR⟩ hG₀ hi₀).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hE1 hE1)) (by positivity)
  · have hslow (r : ℝ) : Slow (ENNReal.ofReal E) fun a => ENNReal.ofReal |r⁻¹| * J r (G r) a := fun a a' h => by
      have := slow_spread (half_pos hc).le (r / R) (fun b => weight b * G r b) a a' h
      rw [hE2] at this
      dsimp only [J, cloud]
      calc _ ≤ ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ k) * (ENNReal.ofReal (K * ((r / R) ^ θ) ^ l) *
        (ENNReal.ofReal E * spread (c / 2) (r / R) (fun b => weight b * G r b) a'))) := by gcongr
        _ = _ := by ring
    refine (lintegral_slow_comm_ge (volume.restrict (Set.Ioc R' R)) (pinnedVolume l) ENNReal.ofReal_ne_top (.of_forall hslow)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ E * E), ENNReal.ofReal_mul (by positivity : 0 ≤ E), mul_assoc (ENNReal.ofReal E * ENNReal.ofReal E)]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hJ r (hsub hr) (hG r (hsub hr)).1 (hG r (hsub hr)).2) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * K)]
    ring
  · intro f x a t η hf ht hη
    obtain ⟨Ω, mΩ, P, U, V, h1, h2⟩ := HT f hf l hl hl4 (fun i => x + a i) t ht
    refine (mul_le_mul_right (value_le_lintegral hR h1) _).trans ?_
    rw [mul_add, mul_add, ← lintegral_const_mul' (μ := volume.restrict (Set.Ioc R' R)) (weight a) _ (by rw [weight_eq]; exact ENNReal.ofReal_ne_top), ← lintegral_const_mul' _ _ (amp_ne_top _ _)]
    refine add_le_add ?_ (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_)
    · obtain ⟨F, h3, h4⟩ := h2 R' ⟨le_rfl, hR⟩
      have h5 := (mul_le_mul_right (lintegral_mono_ae (f := fun ω => ENNReal.ofReal |jetSeries (T R') (U ω R') (V ω R')|) (h3.mono fun ω h => by rw [h.1])) _).trans
        (hV hb₀ hG₀ hi₀ (hρ R' ⟨le_rfl, hR⟩).1 (hρ R' ⟨le_rfl, hR⟩).2 hθ (h3.mono fun ω h => h.2) h4 hη)
      calc _ = ENNReal.ofReal (lossFactor κ R' R) * (weight a * ∫⁻ ω, ENNReal.ofReal |jetSeries (T R') (U ω R') (V ω R')| ∂P) := by ring
        _ ≤ ENNReal.ofReal ((R' / R) ^ k) * ((amp f fun i => x + a i) * (ENNReal.ofReal η * cloud K c θ (R' / R) G₀ a)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hLoss R' ⟨le_rfl, hR⟩)) h5
        _ = _ := by dsimp only [J]; ring
    · obtain ⟨F, h3, h4⟩ := h2 r (hsub hr)
      have h5 := hV (hb r (hsub hr)) (hG r (hsub hr)).1 (hG r (hsub hr)).2 (hρ r (hsub hr)).1 (hρ r (hsub hr)).2 hθ (h3.mono fun ω h => h.2) h4 (κ := 1) (.inl le_rfl)
      rw [ENNReal.ofReal_one, one_mul] at h5
      have h6 := (mul_le_mul_right (lintegral_mono_ae (f := fun ω => ENNReal.ofReal |jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) (U ω r) (V ω r) + jetSeries (S r) (U ω r) (V ω r)|) (h3.mono fun ω h => by rw [h.1])) _).trans h5
      calc _ = ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal (lossFactor κ r R) *
          (weight a * ∫⁻ ω, ENNReal.ofReal |jetForcing (flowKernel ε r) (logZJet ε g lam r) (T r) (U ω r) (V ω r) + jetSeries (S r) (U ω r) (V ω r)| ∂P)) := by ring
        _ ≤ ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ k) * ((amp f fun i => x + a i) * cloud K c θ (r / R) (G r) a)) :=
          mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (hLoss r (hsub hr))) h6) _
        _ = _ := by dsimp only [J]; ring

end Phi44Eps.Proofs.LinearLoss
