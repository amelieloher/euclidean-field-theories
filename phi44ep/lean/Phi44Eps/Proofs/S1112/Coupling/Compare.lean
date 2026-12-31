module

public import Phi44Eps.Proofs.S1112.Coupling.Consist
import Phi44Eps.Proofs.S10.Lipschitz.Lattice
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Comparison of the two iterations

Paper `paper/phi44eps.tex`, lines 3988–4006. The iterates for the equation on `ℝ³` have amplitudes with moments bounded by those of the noise (`exists_star_iter`), and the iterates on the lattice and on `ℝ³` differ
by a constant times the difference of the noises and the rate `L` (`exists_compare`). The constants do not depend on the number of steps.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.LatticeChain Phi44Eps.Proofs.ObsInnovation

/-- The bound of the moment of order `b` through an integer `p ≥ max(b,4)`. -/
@[expose] noncomputable def upM (K : ℕ → ℝ≥0∞) (b : ℝ) : ℝ≥0∞ := K (max 4 ⌈b⌉₊)

theorem upM_nat (K : ℕ → ℝ≥0∞) {p : ℕ} (hp : 4 ≤ p) : upM K p = K p := by rw [upM, Nat.ceil_natCast, max_eq_right hp]

/-- The hypotheses on the noise on `ℝ³`. -/
structure StarNoise {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (N : ℝ → Ω → Space → ℝ) (K : ℕ → ℝ≥0∞) : Prop where
  meas : JM N
  fin : ∀ p, 4 ≤ p → K p ≠ ⊤
  amp : ∀ l, 1 ≤ l → AmpLe P (fun ω y => N l ω (l • y)) K

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem nmLe_of_amp {X : ℝ → Ω → Space → ℝ} {K : ℕ → ℝ≥0∞} (hX : JM X) (hK : ∀ l, 1 ≤ l → AmpLe P (fun ω y => X l ω (l • y)) K) {b : ℝ} (hb : 1 ≤ b) : NmLe P b X (upM K b) := fun s hs z => by
  have hs0 : 0 < s := one_pos.trans_le hs
  have h4 := (hK s hs).nm_apply_le (le_max_left 4 ⌈b⌉₊) (s⁻¹ • z)
  simp only [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul] at h4
  exact (nm_le_nm (one_pos.trans_le hb) ((Nat.le_ceil b).trans (by exact_mod_cast le_max_right 4 ⌈b⌉₊)) (hX.pt s z).enorm).trans h4

/-- **The iterates on `ℝ³`.** -/
theorem exists_star_iter : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ}, StarHyp ε → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → Space → ℝ} {K : ℕ → ℝ≥0∞}, StarNoise P N K → ∀ n : ℕ,
    Good P {f | IsC2Source f} (iter (bexp ε) (starB ε) N n) ∧ (∀ b, 1 ≤ b → NmLe P b (iter (bexp ε) (starB ε) N n) (4 * upM K b)) ∧
      ∀ l, 1 ≤ l → AmpLe P (fun ω y => iter (bexp ε) (starB ε) N n l ω (l • y)) fun p => C * K p := by
  obtain ⟨C, hC, h1⟩ := ampLe_step
  refine ⟨1 + C * 4, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hC (by simp)⟩, fun {ε} h {Ω} _ {P} _ {N K} hN n => ?_⟩
  have h2 (n : ℕ) := (drift_star (P := P) h).nm_iter_le (bexp_pos h.small.1) (kap_div_le h.small) hN.meas (keeps_star h hN.fin hN.amp) (M := upM K) (fun b _ => hN.fin _ (le_max_left _ _))
    (fun b hb => nmLe_of_amp hN.meas hN.amp hb) n
  refine ⟨(h2 n).1, (h2 n).2, fun l hl => ?_⟩
  cases n with
  | zero =>
    have h0 : AmpLe P (fun _ : Ω => (0 : Space → ℝ)) fun p => (1 + C * 4) * K p := fun b => by
      refine ⟨fun _ => 0, measurable_const, fun p hp => ?_, .of_forall fun ω => ⟨contDiff_const, fun k _ z => ?_⟩⟩
      · rw [nm_zero (by exact_mod_cast (by omega : 0 < p))]
        exact zero_le
      · have h : iteratedFDeriv ℝ k (0 : Space → ℝ) z = 0 := by simp
        simp [h]
    exact h0
  | succ n =>
    refine (h1 h (JM.iter (dm_starB h) hN.meas n) (h2 n).1 (A := fun p => 4 * K p) (fun p hp => ENNReal.mul_ne_top (by simp) (hN.fin p hp)) (fun p hp => ?_) l hl (hN.amp l hl)).mono fun p _ => le_of_eq (by ring)
    have h3 := (h2 n).2 p (by exact_mod_cast (by omega : 1 ≤ p))
    rwa [upM_nat K hp] at h3

end

private theorem ofReal_beta_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 10)) (D E : ℝ≥0∞) : ENNReal.ofReal (1 / bexp ε) * (ENNReal.ofReal (kap ε) * D + E) ≤ ENNReal.ofReal (3 / 4) * D + E := by
  have hβ := bexp_pos hε.1
  have hβ1 : 1 ≤ bexp ε := by unfold bexp alphaExp; linarith [hε.1]
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (mul_le_of_le_one_left' ?_)
  · rw [one_div_mul_eq_div]
    exact kap_div_le hε
  · rw [ENNReal.ofReal_le_one, one_div]
    exact inv_le_one_of_one_le₀ hβ1

theorem nm_tri {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : ℝ} (hb : 1 ≤ b) {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) {A B : ℝ≥0∞} (h1 : nm P b (fun ω => ‖X ω - Y ω‖ₑ) ≤ A)
    (h2 : nm P b (fun ω => ‖Y ω - Z ω‖ₑ) ≤ B) : nm P b (fun ω => ‖X ω - Z ω‖ₑ) ≤ A + B := by
  refine (nm_mono (one_pos.trans_le hb) fun ω => ?_).trans ((nm_add_le hb (hX.sub hY).enorm (hY.sub hZ).enorm).trans (add_le_add h1 h2))
  rw [← sub_add_sub_cancel (X ω) (Y ω) (Z ω)]
  exact enorm_add_le _ _

/-- One step for two different equations. -/
theorem nm_step_sub_step_le {Ω E E' : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace E'] {P : Measure Ω} [SFinite P] {β b : ℝ} (hβ : 0 < β) (hb : 1 ≤ b) {B : ℝ → (E → ℝ) → E → ℝ} {B' : ℝ → (E' → ℝ) → E' → ℝ}
    (hB : DM Ω B) (hB' : DM Ω B') {N X : ℝ → Ω → E → ℝ} {N' Y : ℝ → Ω → E' → ℝ} (hN : JM N) (hX : JM X) (hN' : JM N') (hY : JM Y) (x : E) (z : E') {δ D : ℝ≥0∞} {l : ℝ} (hl : 1 ≤ l)
    (h1 : nm P b (fun ω => ‖N l ω x - N' l ω z‖ₑ) ≤ δ) (h2 : ∀ s, 1 ≤ s → nm P b (fun ω => ‖B s (X s ω) x - B' s (Y s ω) z‖ₑ) ≤ D) :
    nm P b (fun ω => ‖step β B N X l ω x - step β B' N' Y l ω z‖ₑ) ≤ δ + ENNReal.ofReal (1 / β) * D := by
  have hF : Measurable fun q : ℝ × Ω => B q.1 (X q.1 q.2) x := (hB X hX).comp (measurable_id.prodMk measurable_const)
  have hF' : Measurable fun q : ℝ × Ω => B' q.1 (Y q.1 q.2) z := (hB' Y hY).comp (measurable_id.prodMk measurable_const)
  have hI := nm_integral_wt_sub_le (P := P) hβ hb hF hF' h2 hl
  have hsm {F : ℝ × Ω → ℝ} (hF : Measurable F) : Measurable fun ω => ∫ s, wt β l s * F (s, ω) := by
    have h3 : Measurable fun q : Ω × ℝ => wt β l q.2 := (measurable_wt β).comp (measurable_const.prodMk measurable_snd)
    have h4 : Measurable fun q : Ω × ℝ => wt β l q.2 * F (q.2, q.1) := h3.mul (hF.comp measurable_swap)
    exact (h4.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hsplit (ω : Ω) : ‖step β B N X l ω x - step β B' N' Y l ω z‖ₑ ≤ ‖N l ω x - N' l ω z‖ₑ + ‖(∫ s, wt β l s * B s (X s ω) x) - ∫ s, wt β l s * B' s (Y s ω) z‖ₑ := by
    rw [step, step, add_sub_add_comm]
    exact enorm_add_le _ _
  exact (nm_mono (one_pos.trans_le hb) hsplit).trans ((nm_add_le hb ((hN.pt l x).sub (hN'.pt l z)).enorm ((hsm hF).sub (hsm hF')).enorm).trans (add_le_add h1 hI))

private theorem linearSources_of_c2 {R : ℝ} (hR : 0 < R) {f : Space → ℝ} (hf : IsC2Source f) : (fun y : Site => f (scaledSite R y)) ∈ linearSources := by
  have h1 : unitSource 0 R f ∈ linearSources := FixedLipschitz.isSource_unit hR (c2_lin hf).2
  have h2 := smul_mem_linearSources h1 (R ^ (-((3 + alphaExp 0) / 2)))⁻¹
  have e : (R ^ (-((3 + alphaExp 0) / 2)))⁻¹ • unitSource 0 R f = fun y : Site => f (scaledSite R y) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, unitSource, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hR _).ne']
  rwa [e] at h2

/-- **The iterates on the lattice and on `ℝ³`.** -/
theorem exists_compare : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {R Ca L : ℝ}, StarHyp ε → LatHyp ε g (criticalMass ε g) R → 0 ≤ Ca → R⁻¹ ≤ L → (∀ u, R ≤ u → RateAt ε g u Ca L) →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → Space → ℝ} {K : ℕ → ℝ≥0∞} {N' : ℝ → Ω → Field} {M : ℝ → ℝ≥0∞}, StarNoise P N K → JM N' →
      (∀ b, 1 ≤ b → M b ≠ ⊤) → (∀ b, 1 ≤ b → NmLe P b N' (M b)) → ∀ {b : ℝ}, 1 ≤ b → ∀ {p : ℕ}, 4 ≤ p → 80 * b ≤ p → ∀ {δ : ℝ≥0∞},
        (∀ l, 1 ≤ l → ∀ x : Site, nm P b (fun ω => ‖N' l ω x - N l ω (scaledSite R x)‖ₑ) ≤ δ) → ∀ n : ℕ, ∀ l, 1 ≤ l → ∀ x : Site,
          nm P b (fun ω => ‖iter (bexp ε) (latB ε g (criticalMass ε g) R) N' n l ω x - iter (bexp ε) (starB ε) N n l ω (scaledSite R x)‖ₑ) ≤
            4 * (δ + C * (1 + ENNReal.ofReal Ca) * ENNReal.ofReal L * (1 + C * K p) ^ 80) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_star_iter
  obtain ⟨C₂, hC₂, h2⟩ := nm_latB_sub_starB_le
  refine ⟨max C₁ C₂, (max_lt hC₁.lt_top hC₂.lt_top).ne, ?_⟩
  intro ε g R Ca L h hl hCa hRL hr Ω _ P _ N K N' M hN hN' hMt hM b hb p hp4 hp δ hδ n
  have hb0 : 0 < b := one_pos.trans_le hb
  have hβ := bexp_pos h.small.1
  obtain ⟨E, hE⟩ : ∃ E, max C₁ C₂ * (1 + ENNReal.ofReal Ca) * ENNReal.ofReal L * (1 + max C₁ C₂ * K p) ^ 80 = E := ⟨_, rfl⟩
  rw [hE]
  have hX (n : ℕ) := (drift_lat (P := P) hl).nm_iter_le hβ (kap_div_le h.small) hN' (keeps_lat hl hN' hMt hM) hMt hM n
  have hY (n : ℕ) := h1 h hN n
  have hYm (n : ℕ) : JM (iter (bexp ε) (starB ε) N n) := JM.iter (dm_starB h) hN.meas n
  have hXm (n : ℕ) : JM (iter (bexp ε) (latB ε g (criticalMass ε g) R) N' n) := JM.iter (dm_latB Ω hl) hN' n
  have hYs (n : ℕ) : JM fun s ω (y : Site) => iter (bexp ε) (starB ε) N n s ω (scaledSite R y) := by
    have h3 : Measurable fun q : (ℝ × Ω) × Site => (q.1, scaledSite R q.2) := measurable_fst.prodMk ((measurable_of_countable (scaledSite R)).comp measurable_snd)
    have h4 := Measurable.comp (hYm n) h3
    simp only [Function.comp_def] at h4
    exact h4
  have hYat (n : ℕ) (s : ℝ) : Measurable fun q : Ω × Space => iter (bexp ε) (starB ε) N n s q.1 q.2 := by
    have h3 : Measurable fun q : Ω × Space => ((s, q.1), q.2) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have h4 := Measurable.comp (hYm n) h3
    simp only [Function.comp_def] at h4
    exact h4
  induction n with
  | zero =>
    intro l _ x
    simp only [iter, sub_self, enorm_zero]
    rw [nm_zero hb0]
    exact zero_le
  | succ n ih =>
    intro l hl1 x
    set X := iter (bexp ε) (latB ε g (criticalMass ε g) R) N' n with hXd
    set Y := iter (bexp ε) (starB ε) N n with hYd
    have hD (s : ℝ) (hs : 1 ≤ s) : nm P b (fun ω => ‖latB ε g (criticalMass ε g) R s (X s ω) x - starB ε s (Y s ω) (scaledSite R x)‖ₑ) ≤ ENNReal.ofReal (kap ε) * (4 * (δ + E)) + E := by
      have e1 := (drift_lat (P := P) hl).lip s hs b hb (X s) (fun ω y => Y s ω (scaledSite R y)) ((hXm n).at s) ((hYs n).at s) ((hX n).1 s hs)
        (((hY n).1 s hs).mono fun ω hω => linearSources_of_c2 (one_pos.trans_le hl.one_le) hω) (4 * (δ + E)) (ih s hs) x
      have e2 := h2 h hl hCa hRL hr (P := P) hb hp4 hp (hYat n s) hs ((hY n).2.2 s hs) (ENNReal.mul_ne_top hC₁ (hN.fin 4 le_rfl)) (ENNReal.mul_ne_top hC₁ (hN.fin p hp4)) x
      have e3 : C₂ * (1 + ENNReal.ofReal Ca) * ENNReal.ofReal L * (1 + C₁ * K p) ^ 80 ≤ E := by
        rw [← hE]
        gcongr
        exacts [le_max_right _ _, le_max_left _ _]
      exact nm_tri hb ((dm_latB Ω hl X (hXm n)).pt s x) ((dm_latB Ω hl _ (hYs n)).pt s x) ((dm_starB h Y (hYm n)).pt s _) e1 (e2.trans e3)
    refine (nm_step_sub_step_le hβ hb (dm_latB Ω hl) (dm_starB h) hN' (hXm n) hN.meas (hYm n) x (scaledSite R x) hl1 (hδ l hl1 x) hD).trans ((add_le_add le_rfl (ofReal_beta_le h.small _ _)).trans_eq ?_)
    calc δ + (ENNReal.ofReal (3 / 4) * (4 * (δ + E)) + E) = (δ + E) + ENNReal.ofReal (3 / 4) * (4 * (δ + E)) := by ring
      _ = _ := quarter_add _

end Phi44Eps.Proofs.ObsCoupling
