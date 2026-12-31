module

public import Phi44Eps.Proofs.S1112.Coupling.Compare
import Phi44Eps.Proofs.S1112.Coupling.Limit
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The solution on `ℝ³` at the length one

Paper `paper/phi44eps.tex`, lines 3990–3998. The functionals `dW_*(X^n_s(s·))[q_{w,p}]` of the iterates converge at a geometric rate, and `η = N_1 + J` with the integral `J` of the limits is a function of
class `C²` whose amplitude has bounded moments; the iterates at the length one converge to it at a geometric rate (`exists_star_limit`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.KernelNorm

/-- The density of the drift. -/
@[expose] noncomputable def starG {Ω : Type*} (ε : ℝ) (X : ℝ → Ω → Space → ℝ) (q : Par × Ω) : ℝ := alphaExp ε * cutMass ε 1 * starF ε q.1.2.1 q.1.2.2 fun x => X q.1.1 q.2 (q.1.1 • x)

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ε : ℝ}

theorem meas_starG (h : StarHyp ε) {X : ℝ → Ω → Space → ℝ} (hX : JM X) : Measurable (starG ε X) := (measurable_starG h hX).const_mul _

private theorem kap_le_two (h : StarHyp ε) : ENNReal.ofReal (kap ε) ≤ 2 := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold kap alphaExp
  linarith [h.small.2]

/-- Differences of the densities. -/
private theorem nm_starG_sub_le (h : StarHyp ε) {b : ℝ} (hb : 1 ≤ b) {X X' : ℝ → Ω → Space → ℝ} (hX : JM X) (hX' : JM X') (hg : Good P {f | IsC2Source f} X) (hg' : Good P {f | IsC2Source f} X') {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hd : NmLe P b (fun s ω x => X s ω x - X' s ω x) A) {s : ℝ} (hs : 1 ≤ s) (c : Space × Space) : nm P b (fun ω => ‖starG ε X ((s, c), ω) - starG ε X' ((s, c), ω)‖ₑ) ≤ 2 * qmass c.1 c.2 * A := by
  have ha0 : 0 ≤ alphaExp ε * cutMass ε 1 := mul_nonneg (alphaExp_pos h.small.1).le (cutMass_one_pos h.small').le
  have hF {X : ℝ → Ω → Space → ℝ} (hX : JM X) : Measurable fun ω => fun x : Space => X s ω (s • x) := (measurable_scaleField hX).comp measurable_prodMk_left
  have hS {X : ℝ → Ω → Space → ℝ} (hX : JM X) : Measurable fun ω => starF ε c.1 c.2 fun x => X s ω (s • x) := by
    have h2 := (measurable_starG h hX).comp (measurable_prodMk_left (x := (s, c)))
    simp only [Function.comp_def] at h2
    exact h2
  have h1 := nm_starF_sub_le (P := P) h hb c.1 c.2 (hF hX) (hF hX') ((hg s hs).mono fun ω hω => c2_lin (isC2Source_smul hω s)) ((hg' s hs).mono fun ω hω => c2_lin (isC2Source_smul hω s)) hA fun x => hd s hs (s • x)
  have e (ω : Ω) : ‖starG ε X ((s, c), ω) - starG ε X' ((s, c), ω)‖ₑ =
      ENNReal.ofReal (alphaExp ε * cutMass ε 1) * ‖starF ε c.1 c.2 (fun x => X s ω (s • x)) - starF ε c.1 c.2 (fun x => X' s ω (s • x))‖ₑ := by
    rw [starG, starG, ← mul_sub, enorm_mul, Real.enorm_of_nonneg ha0]
  have hz : Measurable fun ω => ‖starF ε c.1 c.2 (fun x => X s ω (s • x)) - starF ε c.1 c.2 (fun x => X' s ω (s • x))‖ₑ := ((hS hX).sub (hS hX')).enorm
  simp only [e]
  rw [nm_const_mul (one_pos.trans_le hb) _ hz]
  calc _ ≤ ENNReal.ofReal (alphaExp ε * cutMass ε 1) * (ENNReal.ofReal (starC ε) * qmass c.1 c.2 * A) := mul_le_mul_right h1 _
    _ = ENNReal.ofReal (kap ε) * qmass c.1 c.2 * A := by rw [← ofReal_kap h]; ring
    _ ≤ _ := by gcongr; exact kap_le_two h

omit [MeasurableSpace Ω] in
/-- The step through the density. -/
private theorem step_eq {ω : Ω} {N X : ℝ → Ω → Space → ℝ} (y : Space)
    (hs : smoothInt (bexp ε) 1 (fun t => starG ε X (t, ω)) y = ∫ s, wt (bexp ε) 1 s * ∫ c : Space × Space, halfKernel c.1 ((1 / s) • y) * starG ε X ((s, c), ω)) :
    step (bexp ε) (starB ε) N X 1 ω y = N 1 ω y + smoothInt (bexp ε) 1 (fun t => starG ε X (t, ω)) y := by
  rw [hs, step]
  congr 1
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [starB, ← integral_const_mul (alphaExp ε * cutMass ε 1), one_div]
  congr 1
  refine integral_congr_ae (.of_forall fun c => ?_)
  dsimp only [starG]
  ring

private theorem smoothInt_sub {β l : ℝ} {G G' : Par → ℝ} (y : Space) (h : Integrable fun t : Par => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * G t)
    (h' : Integrable fun t : Par => wt β l t.1 * halfKernel t.2.1 ((l / t.1) • y) * G' t) : smoothInt β l (fun t => G t - G' t) y = smoothInt β l G y - smoothInt β l G' y := by
  rw [smoothInt, smoothInt, smoothInt, ← integral_sub h h']
  exact integral_congr_ae (.of_forall fun t => by ring)

private theorem measurable_smoothInt {β l : ℝ} {G : Par × Ω → ℝ} (hG : Measurable G) (y : Space) : Measurable fun ω => smoothInt β l (fun t => G (t, ω)) y := by
  have h1 : Measurable fun q : Ω × Par => (l / q.2.1) • y := (measurable_const.div measurable_snd.fst).smul_const y
  have h2 : Measurable fun q : Ω × Par => ((q.2.2.1, (l / q.2.1) • y) : Space × Space) := Measurable.prodMk measurable_snd.snd.fst h1
  have h3 := (Continuous.measurable continuous_halfKernel).comp h2
  simp only [Function.comp_def] at h3
  have h4 : Measurable fun q : Ω × Par => wt β l q.2.1 := (measurable_wt β).comp (measurable_const.prodMk measurable_snd.fst)
  have h5 : Measurable fun q : Ω × Par => wt β l q.2.1 * halfKernel q.2.2.1 ((l / q.2.1) • y) * G (q.2, q.1) := (h4.mul h3).mul (hG.comp measurable_swap)
  exact (h5.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Par))).measurable

end

/-- The limit of the densities. -/
private noncomputable def gInf {Ω : Type} (ε : ℝ) (N : ℝ → Ω → Space → ℝ) (q : Par × Ω) : ℝ := limUnder atTop fun n => starG ε (iter (bexp ε) (starB ε) N n) q

private theorem gInf_spec {ε : ℝ} (h : StarHyp ε) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → Space → ℝ} {K : ℕ → ℝ≥0∞} (hN : StarNoise P N K) {Q : ℝ≥0∞} (hQ : Q ≠ ⊤)
    (hQm : ∀ w p : Space, qmass w p ≤ Q * ENNReal.ofReal (Real.exp (-‖w - p‖))) :
    Measurable (gInf ε N) ∧ ∀ n, KerLe P (fun q => gInf ε N q - starG ε (iter (bexp ε) (starB ε) N n) q) fun p => ENNReal.ofReal (3 / 4) ^ n * (32 * Q * K p) := by
  obtain ⟨C, hC, h1⟩ := exists_star_iter
  have hJ (n : ℕ) : JM (iter (bexp ε) (starB ε) N n) := JM.iter (dm_starB h) hN.meas n
  have hG (n : ℕ) := meas_starG h (hJ n)
  refine ⟨(MeasureTheory.StronglyMeasurable.limUnder fun n => (hG n).stronglyMeasurable).measurable, fun n p hp s hs c => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have h2 (n : ℕ) := (drift_star (P := P) h).nm_iter_sub_le (bexp_pos h.small.1) (kap_div_le h.small) hN.meas (keeps_star h hN.fin hN.amp) (M := upM K) (fun b _ => hN.fin _ (le_max_left _ _))
    (fun b hb => nmLe_of_amp hN.meas hN.amp hb) hp1 n
  simp only [upM_nat K hp] at h2
  have hKt : 4 * K p ≠ ⊤ := ENNReal.mul_ne_top (by simp) (hN.fin p hp)
  have hq : qmass c.1 c.2 ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hQ ENNReal.ofReal_ne_top) (hQm _ _)
  have h3 (n : ℕ) : nm P p (fun ω => ‖starG ε (iter (bexp ε) (starB ε) N (n + 1)) ((s, c), ω) - starG ε (iter (bexp ε) (starB ε) N n) ((s, c), ω)‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * (2 * qmass c.1 c.2 * (4 * K p)) := by
    refine (nm_starG_sub_le h hp1 (hJ (n + 1)) (hJ n) (h1 h hN (n + 1)).1 (h1 h hN n).1 (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hKt) (h2 n) hs c).trans_eq ?_
    ring
  have h4 := (limR_spec hp1 (X := fun n ω => starG ε (iter (bexp ε) (starB ε) N n) ((s, c), ω)) (fun n => (hG n).comp measurable_prodMk_left) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hq) hKt) h3).2 n
  refine le_trans h4 ?_
  calc ENNReal.ofReal (3 / 4) ^ n * (4 * (2 * qmass c.1 c.2 * (4 * K p))) ≤ ENNReal.ofReal (3 / 4) ^ n * (4 * (2 * (Q * ENNReal.ofReal (Real.exp (-‖c.1 - c.2‖))) * (4 * K p))) := by gcongr; exact hQm _ _
    _ = _ := by ring

/-- **The solution at the length one.** -/
theorem exists_star_limit : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε : ℝ}, StarHyp ε → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → Space → ℝ} {K : ℕ → ℝ≥0∞}, StarNoise P N K →
    ∃ η : Ω → Space → ℝ, (∀ y, Measurable fun ω => η ω y) ∧ AmpLe P η (fun p => C * K p) ∧
      ∀ (n p : ℕ), 4 ≤ p → ∀ z, nm P p (fun ω => ‖iter (bexp ε) (starB ε) N (n + 1) 1 ω z - η ω z‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * (C * K p) := by
  obtain ⟨C₁, hC₁, h1⟩ := ampLe_smoothInt
  obtain ⟨Q, hQ, hQm⟩ := exists_qmass_le
  refine ⟨1 + C₁ * (32 * Q), ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hC₁ (ENNReal.mul_ne_top (by simp) hQ)⟩, fun {ε} h {Ω} _ {P} _ {N K} hN => ?_⟩
  obtain ⟨hGm, hGd⟩ := gInf_spec h hN hQ hQm
  have hβ : 1 ≤ bexp ε := by unfold bexp alphaExp; linarith [h.small.1]
  have hJ (n : ℕ) : JM (iter (bexp ε) (starB ε) N n) := JM.iter (dm_starB h) hN.meas n
  have hG (n : ℕ) := meas_starG h (hJ n)
  have hfin (n p : ℕ) (hp : 4 ≤ p) : ENNReal.ofReal (3 / 4) ^ n * (32 * Q * K p) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hQ) (hN.fin p hp))
  have hG0 (q : Par × Ω) : starG ε (iter (bexp ε) (starB ε) N 0) q = 0 := by
    have e := starF_zero h q.1.2.1 q.1.2.2
    rw [starG]
    change alphaExp ε * cutMass ε 1 * starF ε q.1.2.1 q.1.2.2 0 = 0
    rw [e, mul_zero]
  have hk0 : KerLe P (gInf ε N) fun p => 32 * Q * K p := by
    have h2 := hGd 0
    simp only [hG0, sub_zero, pow_zero, one_mul] at h2
    exact h2
  have hK0 (p : ℕ) (hp : 4 ≤ p) : 32 * Q * K p ≠ ⊤ := by simpa using hfin 0 p hp
  obtain ⟨hA, hAi⟩ := h1 hβ le_rfl hGm hK0 hk0
  refine ⟨fun ω z => N 1 ω z + smoothInt (bexp ε) 1 (fun t => gInf ε N (t, ω)) z, fun y => (hN.meas.pt 1 y).add (measurable_smoothInt hGm y), ?_, fun n p hp z => ?_⟩
  · have h2 := hN.amp 1 le_rfl
    simp only [one_smul] at h2
    exact (h2.add hA).mono fun p _ => le_of_eq (by ring)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  -- the kernel bound of the iterate
  have hkn : KerLe P (starG ε (iter (bexp ε) (starB ε) N n)) fun p => ENNReal.ofReal (3 / 4) ^ n * (32 * Q * K p) + 32 * Q * K p := by
    intro p hp s hs c
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have m1 : Measurable fun ω => gInf ε N ((s, c), ω) := hGm.comp measurable_prodMk_left
    have m2 : Measurable fun ω => starG ε (iter (bexp ε) (starB ε) N n) ((s, c), ω) := (hG n).comp measurable_prodMk_left
    rw [add_mul]
    refine (nm_mono (one_pos.trans_le hp1) fun ω => ?_).trans ((nm_add_le hp1 (m1.sub m2).enorm m1.enorm).trans (add_le_add (hGd n p hp s hs c) (hk0 p hp s hs c)))
    have h3 := enorm_sub_le (a := gInf ε N ((s, c), ω)) (b := gInf ε N ((s, c), ω) - starG ε (iter (bexp ε) (starB ε) N n) ((s, c), ω))
    rw [sub_sub_cancel, add_comm] at h3
    exact h3
  obtain ⟨-, hBi⟩ := h1 hβ le_rfl (hG n) (fun p hp => ENNReal.add_ne_top.2 ⟨hfin n p hp, hK0 p hp⟩) hkn
  obtain ⟨hD, -⟩ := h1 hβ le_rfl (hGm.sub (hG n)) (fun p hp => hfin n p hp) (hGd n)
  have h2 := hD.nm_apply_le hp z
  have h3 : ∀ᵐ ω ∂P, ‖iter (bexp ε) (starB ε) N (n + 1) 1 ω z - (N 1 ω z + smoothInt (bexp ε) 1 (fun t => gInf ε N (t, ω)) z)‖ₑ ≤
      ‖smoothInt (bexp ε) 1 (fun t => gInf ε N (t, ω) - starG ε (iter (bexp ε) (starB ε) N n) (t, ω)) z‖ₑ := by
    filter_upwards [hAi, hBi] with ω hω hω'
    rw [iter, step_eq z (hω' z).2, smoothInt_sub z (hω z).1 (hω' z).1, add_sub_add_left_eq_sub, ← enorm_neg, neg_sub]
  refine (nm_mono_ae hp0 h3).trans (le_trans h2 ?_)
  calc C₁ * (ENNReal.ofReal (3 / 4) ^ n * (32 * Q * K p)) = ENNReal.ofReal (3 / 4) ^ n * (C₁ * (32 * Q) * K p) := by ring
    _ ≤ _ := by gcongr; exact le_add_self

end Phi44Eps.Proofs.ObsCoupling
