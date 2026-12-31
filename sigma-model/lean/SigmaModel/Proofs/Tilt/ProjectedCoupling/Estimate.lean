module

public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Core
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Pointwise
import SigmaModel.Proofs.Geom.ShortRotation.SpinChordProjection
import SigmaModel.Proofs.Tools.SphereBasics.Geometry
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The one step error and the final chord

Support for `TiltProjectedCoupling`, Step 2 (P2:L5640–5659): the projected one step error is
cubic in the noise scale, the errors add up over the levels of the lag, and the cubic
reconstruction of a chord from its projection gives the chord of the two runs.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

noncomputable section

variable {s : Schedule} {hs : s.Valid} {Z : Type*} [MeasurableSpace Z]
variable {X : Sample hs Z} {μ : Measure Z} {i t : Fin (s.J+1)} {a₀ : Site 0 0} {p K g Cr : ℝ}

private theorem measurable_hat {m : Z → Amb s.n} (hm : Measurable m) :
    Measurable fun z => hat (m z) := by
  unfold hat
  exact hm.norm.inv.smul hm

private theorem measurable_proj {v f : Z → Amb s.n} (hv : Measurable v) (hf : Measurable f) :
    Measurable fun z => Bg.spinProj (v z) (f z) := by
  unfold Bg.spinProj
  exact hf.sub ((hv.inner (𝕜 := ℝ) hf).smul hv)

private theorem measurable_mean (X : Sample hs Z) (l : Fin s.J) (b : Site 0 0)
    (U : (m : Fin (s.J+1)) → Z → Config (s.LevelSite true m) s.n)
    (hU : ∀ m a, Measurable fun z => (U m z (X.site m z a) : Amb s.n)) :
    Measurable fun z => (s.grid hs true l).mean X.φ (U l.castSucc z) (X.site l.succ z b) := by
  simp only [X.mean_eq]
  exact Finset.measurable_fun_sum _ fun e _ =>
    (hU l.castSucc (childOffset b e)).const_smul (weight s X.φ e)

/-- The difference of the two runs at the sites with offset `a`. -/
@[expose] def Sample.err (X : Sample hs Z) (m : Fin (s.J+1)) (z : Z) (a : Site 0 0) : Amb s.n :=
  (X.V m z (X.site m z a) : Amb s.n) - (X.V' m z (X.site m z a) : Amb s.n)

/-- The one step error `e_{l+1} - Q e_l` below the site with offset `b`. -/
@[expose] def Sample.step (X : Sample hs Z) (l : Fin s.J) (z : Z) (b : Site 0 0) : Amb s.n :=
  X.err l.succ z b - ∑ e, weight s X.φ e • X.err l.castSucc z (childOffset b e)

/-- The preliminary chord of the two runs at level `t`, P2:L5640. -/
theorem Atoms.terminal (h : Atoms X μ i t a₀ p K g Cr) [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    (hK : 0 ≤ K) (hg : 0 ≤ g) :
    Lpb μ (4*p) (fun z => ‖X.err t z a₀‖) ((2 * ((t.val - i.val : ℕ) : ℝ) + 1) * (K*g)) := by
  have hr : 1 ≤ 4*p := by linarith
  have hM : 0 ≤ K*g := mul_nonneg hK hg
  have hlv : i.val ≤ t.val := h.level
  have hd : i.val + (t.val - i.val) = t.val := by omega
  obtain ⟨f, hf⟩ := desc_nonempty (L := s.L) (by have := h.side; omega) a₀ (t.val - i.val)
  have h1 := Sample.chain (X := X) (μ := μ) (i := i) (t := t) (a₀ := a₀) X.V hr hM h.measV
    h.chord _ i hd le_rfl f hf
  have h2 := h.initial f hf
  have h3 := Sample.chain (X := X) (μ := μ) (i := i) (t := t) (a₀ := a₀) X.V' hr hM h.measV'
    h.chord' _ i hd le_rfl f hf
  have hd0 : 0 ≤ ((t.val - i.val : ℕ) : ℝ) * (K*g) := mul_nonneg (Nat.cast_nonneg _) hM
  have h12 := h1.add hr h2 hd0 hM
  refine ((h12.add hr h3 (add_nonneg hd0 hM) hd0).mono ?_ (fun _ => norm_nonneg _)
    (ae_of_all _ fun z => ?_)).weaken (le_of_eq (by ring))
  · exact ((h.measV _ _).sub (h.measV' _ _)).norm
  · simp only [Sample.err]
    have e1 := norm_sub_le_norm_sub_add_norm_sub (X.V t z (X.site t z a₀) : Amb s.n)
      (X.V i z (X.site i z f)) (X.V' t z (X.site t z a₀))
    have e2 := norm_sub_le_norm_sub_add_norm_sub (X.V i z (X.site i z f) : Amb s.n)
      (X.V' i z (X.site i z f)) (X.V' t z (X.site t z a₀))
    rw [norm_sub_rev (X.V t z (X.site t z a₀) : Amb s.n) (X.V i z (X.site i z f))] at e1
    linarith

private theorem chord_le_two (u v : Sph s.n) : ‖(u : Amb s.n) - v‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [Tools.spin_norm, Tools.spin_norm, one_add_one_eq_two]

private theorem scalar_bound {c lam Cr K g : ℝ} (hc : c = K*g) (hK : 1 ≤ K) (hg : 0 ≤ g)
    (hlam : 1 ≤ lam) (hCr : 0 ≤ Cr) :
    1/2*c^2 * (lam*c) + 1/2*c^2 * (3*lam*c) +
        (Cr+2) * ((4*lam*c) * c * (c + 4*lam*c + lam*c)) + 4*(K*g^3) ≤
      (24*Cr+54) * K^3 * lam^2 * g^3 := by
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg (by linarith) hg
  have hc3 : 0 ≤ c^3 := pow_nonneg hc0 3
  have hlam2 : lam ≤ lam^2 := by nlinarith
  have h1 : 1/2*c^2 * (lam*c) + 1/2*c^2 * (3*lam*c) ≤ 2 * (lam^2 * c^3) := by
    have := mul_le_mul_of_nonneg_right hlam2 hc3
    nlinarith
  have h2 : (4*lam*c) * c * (c + 4*lam*c + lam*c) ≤ 24 * (lam^2 * c^3) := by
    have := mul_le_mul_of_nonneg_right hlam2 hc3
    nlinarith
  have h3 : 4*(K*g^3) ≤ 4 * (lam^2 * (K^3 * g^3)) := by
    have hK3 : K ≤ K^3 := le_self_pow₀ hK (by norm_num)
    have h4 : K*g^3 ≤ K^3*g^3 := mul_le_mul_of_nonneg_right hK3 (pow_nonneg hg 3)
    have h5 : K^3*g^3 ≤ lam^2 * (K^3 * g^3) :=
      le_mul_of_one_le_left (mul_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg hg 3))
        (one_le_pow₀ hlam)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ Cr+2 by linarith)
  have e : c^3 = K^3*g^3 := by rw [hc, mul_pow]
  rw [e] at h1 h6
  nlinarith

/-- The bound of the projected one step error at one sample point, P2:L5644–5647. -/
private theorem step_pointwise (h : Atoms X μ i t a₀ p K g Cr) (hCr : 0 ≤ Cr) (l : Fin s.J)
    (b : Site 0 0) (z : Z) :
    let y := X.site l.succ z b
    let m := (s.grid hs true l).mean X.φ (X.V l.castSucc z) y
    let m' := (s.grid hs true l).mean X.φ (X.V' l.castSucc z) y
    let v := (X.V t z (X.site t z a₀) : Amb s.n)
    m ≠ 0 ∧ m' ≠ 0 →
    (¬ X.Bad l z y →
      (X.V l.succ z y : Amb s.n) = X.W l z y ∧ (X.V' l.succ z y : Amb s.n) = X.W' l z y) →
    (‖Bg.spinProj (hat m) ((X.W' l z y - hat m') - (X.W l z y - hat m))‖ ≤
        Cr * ‖hat m - hat m'‖ * ‖X.W l z y - hat m‖ *
          (‖X.W l z y - hat m‖ + ‖hat m - hat m'‖) ∧
      ‖(X.W' l z y - hat m') - (X.W l z y - hat m)‖ ≤
        ‖hat m - hat m'‖ * ‖X.W l z y - hat m‖) →
    ‖Bg.spinProj v (X.step l z b)‖ ≤
      1/2 * (∑ e, weight s X.φ e *
          ‖(X.V l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
            X.V l.succ z y‖ ^ 2) * ‖hat m - v‖ +
        1/2 * (∑ e, weight s X.φ e *
          ‖(X.V' l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
            X.V' l.succ z y‖ ^ 2) * ‖hat m' - v‖ +
        (Cr+2) * (‖hat m - hat m'‖ * ‖X.W l z y - hat m‖ *
          (‖X.W l z y - hat m‖ + ‖hat m - hat m'‖ + ‖hat m - v‖)) +
        4 * ({z | X.Bad l z (X.site l.succ z b)}.indicator fun _ => (1:ℝ)) z := by
  intro y m m' v hm0 hgood hr
  have hw0 : ∀ e, 0 ≤ weight s X.φ e := weight_nonneg h.bump
  have hw1 : ∑ e, weight s X.φ e = 1 := sum_weight (hs := hs) h.bump l (h.legal l) h.side
  have hm : m = ∑ e, weight s X.φ e •
      (X.V l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) := X.mean_eq l _ z b
  have hm' : m' = ∑ e, weight s X.φ e •
      (X.V' l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) := X.mean_eq l _ z b
  have hstep : X.step l z b = ((X.V l.succ z y : Amb s.n) - X.V' l.succ z y) - (m - m') := by
    rw [hm, hm']
    simp only [Sample.step, Sample.err, smul_sub, Finset.sum_sub_distrib]
    rfl
  have hm1 : ‖m‖ ≤ 1 := hm ▸ norm_mean_le_one _ _ hw0 hw1
  have hm1' : ‖m'‖ ≤ 1 := hm' ▸ norm_mean_le_one _ _ hw0 hw1
  have hh : 1 - ‖m‖ ≤ 1/2 * ∑ e, weight s X.φ e *
      ‖(X.V l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
        X.V l.succ z y‖ ^ 2 := by
    have := one_sub_norm_mean_le (weight s X.φ)
      (fun e => X.V l.castSucc z (X.site l.castSucc z (childOffset b e))) (X.V l.succ z y) hw1
    simpa only [hm, Subtype.dist_eq, dist_eq_norm] using this
  have hh' : 1 - ‖m'‖ ≤ 1/2 * ∑ e, weight s X.φ e *
      ‖(X.V' l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
        X.V' l.succ z y‖ ^ 2 := by
    have := one_sub_norm_mean_le (weight s X.φ)
      (fun e => X.V' l.castSucc z (X.site l.castSucc z (childOffset b e))) (X.V' l.succ z y) hw1
    simpa only [hm', Subtype.dist_eq, dist_eq_norm] using this
  have s0 : 0 ≤ ∑ e, weight s X.φ e *
      ‖(X.V l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
        X.V l.succ z y‖ ^ 2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) (sq_nonneg _)
  have s0' : 0 ≤ ∑ e, weight s X.φ e *
      ‖(X.V' l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
        X.V' l.succ z y‖ ^ 2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) (sq_nonneg _)
  by_cases hB : X.Bad l z y
  · have h4 : ‖Bg.spinProj v (X.step l z b)‖ ≤ 4 := by
      refine (Tools.spinProj_norm_le (X.V t z (X.site t z a₀)) _).trans ?_
      rw [hstep]
      have h1 := chord_le_two (X.V l.succ z y) (X.V' l.succ z y)
      have h2 : ‖m - m'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      exact (norm_sub_le _ _).trans (by linarith)
    have h1B : ({z | X.Bad l z (X.site l.succ z b)}.indicator fun _ => (1:ℝ)) z = 1 :=
      Set.indicator_of_mem (show z ∈ {z | X.Bad l z (X.site l.succ z b)} from hB) _
    rw [h1B, mul_one]
    refine h4.trans (le_add_of_nonneg_left ?_)
    have hcr : 0 ≤ Cr+2 := by linarith
    positivity
  · have h0B : ({z | X.Bad l z (X.site l.succ z b)}.indicator fun _ => (1:ℝ)) z = 0 :=
      Set.indicator_of_notMem (show z ∉ {z | X.Bad l z (X.site l.succ z b)} from hB) _
    rw [h0B, mul_zero, add_zero]
    obtain ⟨hW, hW'⟩ := hgood hB
    have hneg : X.step l z b = -((X.W' l z y - X.W l z y) - (m' - m)) := by
      rw [hstep, hW, hW']
      abel
    rw [hneg, ← projCLM_apply, map_neg, norm_neg, projCLM_apply]
    exact proj_error_le (X.V t z (X.site t z a₀)) m m' _ _ hm0.1 hm0.2 hm1 hm1' hh hh' hCr
      hr.1 hr.2

/-- The projected one step error is cubic in the noise scale, P2:L5640–5655. -/
theorem Atoms.step_bound (h : Atoms X μ i t a₀ p K g Cr) [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    (hK : 1 ≤ K) (hg : 0 ≤ g) (hCr : 0 ≤ Cr) (l : Fin s.J) (hil : i ≤ l.castSucc)
    (hlt : l.succ ≤ t) (b : Site 0 0) (hb : b ∈ desc s.L a₀ (t.val - l.succ.val)) :
    Lpb μ p (fun z => ‖Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.step l z b)‖)
      ((24*Cr+54) * K^3 * (((t.val - i.val : ℕ) : ℝ) + 1)^2 * g^3) := by
  obtain ⟨lag, hlag⟩ : ∃ lag : ℝ, lag = ((t.val - i.val : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((t.val - l.succ.val : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = K*g := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg hK0 hg
  have hlag0 : 0 ≤ lag := by rw [hlag]; exact Nat.cast_nonneg _
  have hq0 : 0 ≤ q := by rw [hq]; exact Nat.cast_nonneg _
  have hil' : i ≤ l.succ := hil.trans (Fin.castSucc_lt_succ).le
  have hqlag : q + 1 ≤ lag := by
    have h1 : i.val ≤ l.val := hil
    have h2 : l.val + 1 ≤ t.val := hlt
    have h3 : (t.val - l.succ.val) + 1 ≤ t.val - i.val := by
      rw [Fin.val_succ]
      omega
    rw [hq, hlag]
    exact_mod_cast h3
  rw [← hlag]
  have hw0 : ∀ e, 0 ≤ weight s X.φ e := weight_nonneg h.bump
  have hw1 : ∑ e, weight s X.φ e = 1 := sum_weight (hs := hs) h.bump l (h.legal l) h.side
  have hr4 : 1 ≤ 4*p := by linarith
  have hr2 : 1 ≤ 2*p := by linarith
  have hp0 : 0 < p := by linarith
  have mV : ∀ m a, Measurable fun z => (X.V m z (X.site m z a) : Amb s.n) := h.measV
  have mV' : ∀ m a, Measurable fun z => (X.V' m z (X.site m z a) : Amb s.n) := h.measV'
  have mm := measurable_mean X l b X.V mV
  have mm' := measurable_mean X l b X.V' mV'
  simp only [X.mean_eq] at mm mm'
  have mmh := measurable_hat mm
  have mmh' := measurable_hat mm'
  -- the chords of the children to the parent
  have hch := h.chord l hil hlt b hb
  have hch' := h.chord' l hil hlt b hb
  have hdc := Sample.chain (X := X) (μ := μ) (i := i) (t := t) (a₀ := a₀) X.V hr4
    (hc ▸ hc0) mV h.chord (t.val - l.succ.val) l.succ
    (by have : l.succ.val ≤ t.val := hlt; omega) hil' b hb
  have hdc' := Sample.chain (X := X) (μ := μ) (i := i) (t := t) (a₀ := a₀) X.V' hr4
    (hc ▸ hc0) mV' h.chord' (t.val - l.succ.val) l.succ
    (by have : l.succ.val ≤ t.val := hlt; omega) hil' b hb
  have hD := h.terminal hp hK0 hg
  have hno := h.noise l hil hlt b hb
  have hno' := h.noise' l hil hlt b hb
  simp only [X.mean_eq] at hno hno'
  have hbad := h.bad l hil hlt b hb
  rw [← hc] at hch hch' hdc hdc' hD hno hno'
  rw [← hq] at hdc hdc'
  rw [← hlag] at hD
  -- the children chords, their average and the second order term
  have hM := Lpb.average hr4 hw0 hw1 hch hc0
  have hM' := Lpb.average hr4 hw0 hw1 hch' hc0
  have hsq : ∀ {F : Z → ℝ}, Lpb μ (4*p) F c → Lpb μ (2*p) (fun z => F z ^ 2) (c^2) := by
    intro F hF
    refine Lpb.pow (n := 2) (by norm_num) ?_ hc0
    rwa [show 2*p*((2:ℕ):ℝ) = 4*p by push_cast; ring]
  have hH := (Lpb.average hr2 hw0 hw1 (fun e => hsq (hch e)) (sq_nonneg c)).const_mul
    (show (0:ℝ) ≤ 1/2 by norm_num)
  have hH' := (Lpb.average hr2 hw0 hw1 (fun e => hsq (hch' e)) (sq_nonneg c)).const_mul
    (show (0:ℝ) ≤ 1/2 by norm_num)
  -- the random quantities
  obtain ⟨α, hα⟩ : ∃ α : Z → Amb s.n, α = fun z => (X.V l.succ z (X.site l.succ z b) : Amb s.n) :=
    ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α' : Z → Amb s.n,
      α' = fun z => (X.V' l.succ z (X.site l.succ z b) : Amb s.n) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Z → Amb s.n, v = fun z => (X.V t z (X.site t z a₀) : Amb s.n) :=
    ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : Z → Amb s.n, v' = fun z => (X.V' t z (X.site t z a₀) : Amb s.n) :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Z → Amb s.n, m = fun z => ∑ e, weight s X.φ e •
      (X.V l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : Z → Amb s.n, m' = fun z => ∑ e, weight s X.φ e •
      (X.V' l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) := ⟨_, rfl⟩
  have mα : Measurable α := hα ▸ mV l.succ b
  have mα' : Measurable α' := hα' ▸ mV' l.succ b
  have mv : Measurable v := hv ▸ mV t a₀
  have mv' : Measurable v' := hv' ▸ mV' t a₀
  have mmm : Measurable m := hm ▸ mm
  have mmm' : Measurable m' := hm' ▸ mm'
  have mh : Measurable fun z => hat (m z) := measurable_hat mmm
  have mh' : Measurable fun z => hat (m' z) := measurable_hat mmm'
  have mW : Measurable fun z => X.W l z (X.site l.succ z b) := h.measW l b
  have mW' : Measurable fun z => X.W' l z (X.site l.succ z b) := h.measW' l b
  have hqc : Lpb μ (4*p) (fun z => ‖α z - v z‖) (q*c) := by
    subst hα hv
    exact hdc
  have hqc' : Lpb μ (4*p) (fun z => ‖α' z - v' z‖) (q*c) := by
    subst hα' hv'
    exact hdc'
  have hDv : Lpb μ (4*p) (fun z => ‖v z - v' z‖) ((2*lag+1)*c) := by
    subst hv hv'
    exact hD
  have hq_lag : q*c ≤ (lag - 1)*c := mul_le_mul_of_nonneg_right (by linarith) hc0
  -- the three distances
  have hae : ∀ᵐ z ∂μ, m z ≠ 0 ∧ m' z ≠ 0 := by
    filter_upwards [h.mean0] with z hz
    have := hz l hil hlt (X.site l.succ z b)
    rw [X.mean_eq, X.mean_eq] at this
    rw [hm, hm']
    exact this
  have hd : Lpb μ (4*p) (fun z => ‖hat (m z) - v z‖) ((lag+1)*c) := by
    have h2 := hM.const_mul (show (0:ℝ) ≤ 2 by norm_num)
    have h3 := h2.add hr4 hqc (by positivity) (mul_nonneg hq0 hc0)
    refine (h3.mono (mh.sub mv).norm (fun _ => norm_nonneg _) ?_).weaken (by linarith)
    filter_upwards [hae] with z hz
    refine (norm_sub_le_norm_sub_add_norm_sub _ (α z) _).trans (add_le_add ?_ le_rfl)
    have := dist_hat_mean_le (weight s X.φ)
      (fun e => X.V l.castSucc z (X.site l.castSucc z (childOffset b e)))
      (X.V l.succ z (X.site l.succ z b)) hw0 hw1 (by simpa only [hm] using hz.1)
    simpa only [hm, hα, Subtype.dist_eq, dist_eq_norm] using this
  have hd' : Lpb μ (4*p) (fun z => ‖hat (m' z) - v z‖) (3*(lag+1)*c) := by
    have h2 := hM'.const_mul (show (0:ℝ) ≤ 2 by norm_num)
    have h3 := h2.add hr4 hqc' (by positivity) (mul_nonneg hq0 hc0)
    have h4 := h3.add hr4 hDv (add_nonneg (by positivity) (mul_nonneg hq0 hc0)) (by positivity)
    refine (h4.mono (mh'.sub mv).norm (fun _ => norm_nonneg _) ?_).weaken (by linarith)
    filter_upwards [hae] with z hz
    have e1 := norm_sub_le_norm_sub_add_norm_sub (hat (m' z)) (α' z) (v z)
    have e2 := norm_sub_le_norm_sub_add_norm_sub (α' z) (v' z) (v z)
    rw [norm_sub_rev (v' z) (v z)] at e2
    have := dist_hat_mean_le (weight s X.φ)
      (fun e => X.V' l.castSucc z (X.site l.castSucc z (childOffset b e)))
      (X.V' l.succ z (X.site l.succ z b)) hw0 hw1 (by simpa only [hm'] using hz.2)
    have e3 : ‖hat (m' z) - α' z‖ ≤ 2 * ∑ e, weight s X.φ e *
        ‖(X.V' l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
          X.V' l.succ z (X.site l.succ z b)‖ := by
      simpa only [hm', hα', Subtype.dist_eq, dist_eq_norm] using this
    change ‖hat (m' z) - v z‖ ≤ _
    linarith
  have ha : Lpb μ (4*p) (fun z => ‖hat (m z) - hat (m' z)‖) (4*(lag+1)*c) := by
    refine ((hd.add hr4 hd' (by positivity) (by positivity)).mono (mh.sub mh').norm
      (fun _ => norm_nonneg _) (ae_of_all _ fun z => ?_)).weaken (le_of_eq (by ring))
    have e1 := norm_sub_le_norm_sub_add_norm_sub (hat (m z)) (v z) (hat (m' z))
    rwa [norm_sub_rev (v z)] at e1
  have hη : Lpb μ (3*p) (fun z => ‖X.W l z (X.site l.succ z b) - hat (m z)‖) c := by
    subst hm
    exact hno
  -- Hoelder
  have h2p : 0 < 2*p := by linarith
  have h3p : 0 < 3*p := by linarith
  have hT1 := Lpb.mul h2p h2p hp0 (by field_simp; ring) hH (hd.exponent (by linarith))
    (mul_nonneg (by norm_num) (sq_nonneg c))
  have hT2 := Lpb.mul h2p h2p hp0 (by field_simp; ring) hH' (hd'.exponent (by linarith))
    (mul_nonneg (by norm_num) (sq_nonneg c))
  have ha3 := ha.exponent (r := 3*p) (by linarith)
  have hd3 := hd.exponent (r := 3*p) (by linarith)
  have hr3 : 1 ≤ 3*p := by linarith
  have hS := (hη.add hr3 ha3 hc0 (by positivity)).add hr3 hd3
    (add_nonneg hc0 (by positivity)) (by positivity)
  have haη := Lpb.mul h3p h3p (show 0 < 3*p/2 by linarith) (by field_simp; ring) ha3 hη
    (by positivity)
  have hT3 := Lpb.mul (show 0 < 3*p/2 by linarith) h3p hp0 (by field_simp; ring) haη hS
    (mul_nonneg (by positivity) hc0)
  have hT3' := hT3.const_mul (show 0 ≤ Cr+2 by linarith)
  have hT4 := hbad.const_mul (show (0:ℝ) ≤ 4 by norm_num)
  have n1 : 0 ≤ 1/2*c^2 * ((lag+1)*c) := by positivity
  have n2 : 0 ≤ 1/2*c^2 * (3*(lag+1)*c) := by positivity
  have n3 : 0 ≤ (Cr+2) * (4*(lag+1)*c * c * (c + 4*(lag+1)*c + (lag+1)*c)) :=
    mul_nonneg (by linarith) (by positivity)
  have n4 : 0 ≤ 4*(K*g^3) := mul_nonneg (by norm_num) (mul_nonneg hK0 (pow_nonneg hg 3))
  have hp1 : 1 ≤ p := hp
  have htot := ((hT1.add hp1 hT2 n1 n2).add hp1 hT3' (add_nonneg n1 n2) n3).add hp1 hT4
    (add_nonneg (add_nonneg n1 n2) n3) n4
  have mstep : Measurable fun z => X.step l z b := by
    unfold Sample.step Sample.err
    exact ((mV _ _).sub (mV' _ _)).sub (Finset.measurable_fun_sum _ fun e _ =>
      ((mV l.castSucc (childOffset b e)).sub (mV' _ _)).const_smul (weight s X.φ e))
  refine (htot.mono (measurable_proj (hv ▸ mv) mstep).norm (fun _ => norm_nonneg _) ?_).weaken
    (scalar_bound hc hK hg (by linarith) hCr)
  filter_upwards [h.good, h.rot, h.mean0] with z hgood hrot hm0
  have key := step_pointwise h hCr l b z (hm0 l hil hlt _) (hgood l hil hlt _)
    (hrot l hil hlt _)
  simp only [X.mean_eq] at key
  simp only [hm, hm', hv]
  exact key

/-- The part of the error at level `m` which is not the bump average of the initial error. -/
@[expose] def Sample.excess (X : Sample hs Z) (i m : Fin (s.J+1)) (z : Z) (b : Site 0 0) :
    Amb s.n :=
  X.err m z b - Cal.bumpAverage s hs true X.φ i m
    (fun y => (X.V i z y : Amb s.n) - (X.V' i z y : Amb s.n)) (X.site m z b)

omit [MeasurableSpace Z] in
/-- One level of the expansion `e_{l+1} = Q e_l + (e_{l+1} - Q e_l)`, P2:L5636. -/
theorem Sample.excess_succ (X : Sample hs Z) (i : Fin (s.J+1)) (l : Fin s.J)
    (hil : i ≤ l.castSucc) (z : Z) (b : Site 0 0) :
    X.excess i l.succ z b = X.step l z b +
      ∑ e, weight s X.φ e • X.excess i l.castSucc z (childOffset b e) := by
  have h1 := bumpAverage_succ (hs := hs) X.φ i l hil
    (fun y => (X.V i z y : Amb s.n) - (X.V' i z y : Amb s.n)) (X.site l.succ z b)
  have h2 := sum_Q_smul (hs := hs) X.φ l (X.site l.succ z b)
    (fun x => Cal.bumpAverage s hs true X.φ i l.castSucc
      (fun y => (X.V i z y : Amb s.n) - (X.V' i z y : Amb s.n)) x)
  have h3 := h1.trans (h2.trans
    (Finset.sum_congr rfl fun e _ => by rw [X.child_site]))
  unfold Sample.excess Sample.step
  rw [h3]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- The projected errors add up over the levels of the lag, P2:L5650–5655. -/
theorem Atoms.projected (h : Atoms X μ i t a₀ p K g Cr) [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    (hK : 1 ≤ K) (hg : 0 ≤ g) (hCr : 0 ≤ Cr) (d : ℕ) :
    ∀ m : Fin (s.J+1), m.val = i.val + d → m ≤ t → ∀ b ∈ desc s.L a₀ (t.val - m.val),
      Measurable (fun z => X.excess i m z b) ∧
      Lpb μ p (fun z => ‖Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.excess i m z b)‖)
        (d * ((24*Cr+54) * K^3 * (((t.val - i.val : ℕ) : ℝ) + 1)^2 * g^3)) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ,
      B = (24*Cr+54) * K^3 * (((t.val - i.val : ℕ) : ℝ) + 1)^2 * g^3 := ⟨_, rfl⟩
  have hB : 0 ≤ B := by
    rw [hBdef]
    have : 0 ≤ K := by linarith
    have : 0 ≤ 24*Cr+54 := by linarith
    positivity
  rw [← hBdef]
  induction d with
  | zero =>
    intro m hm _ b _
    obtain rfl : m = i := Fin.ext (by omega)
    have e : ∀ z, X.excess m m z b = 0 := by
      intro z
      unfold Sample.excess Sample.err
      rw [bumpAverage_self, sub_self]
    refine ⟨by simp only [e]; exact measurable_const, ?_⟩
    have e0 : ∀ v : Amb s.n, Bg.spinProj v 0 = 0 := fun v => by
      rw [← projCLM_apply, map_zero]
    simp only [e, e0, norm_zero, Nat.cast_zero, zero_mul]
    exact Lpb.zero
  | succ d ih =>
    intro m hm hmt b hb
    have htJ : t.val < s.J + 1 := t.isLt
    have hmt' : m.val ≤ t.val := hmt
    obtain ⟨l, rfl⟩ : ∃ l : Fin s.J, l.succ = m :=
      ⟨⟨i.val + d, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hlv : l.val = i.val + d := by
      simp only [Fin.val_succ] at hm
      omega
    have hil : i ≤ l.castSucc := Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have hlt : l.castSucc ≤ t := (Fin.castSucc_lt_succ).le.trans hmt
    have hchild : ∀ e : Fin s.L × Fin s.L,
        childOffset b e ∈ desc s.L a₀ (t.val - l.castSucc.val) := by
      intro e
      have h1 : t.val - l.castSucc.val = (t.val - l.succ.val) + 1 := by
        simp only [Fin.val_succ, Fin.val_castSucc] at hmt' ⊢
        omega
      rw [h1]
      exact childOffset_mem hb e
    have IH := fun e => ih l.castSucc (by simp only [Fin.val_castSucc]; omega) hlt _ (hchild e)
    have mstep : Measurable fun z => X.step l z b := by
      unfold Sample.step Sample.err
      exact ((h.measV _ _).sub (h.measV' _ _)).sub (Finset.measurable_fun_sum _ fun e _ =>
        ((h.measV l.castSucc (childOffset b e)).sub (h.measV' _ _)).const_smul
          (weight s X.φ e))
    have mex : Measurable fun z => X.excess i l.succ z b := by
      simp only [X.excess_succ i l hil]
      exact mstep.add (Finset.measurable_fun_sum _ fun e _ =>
        (IH e).1.const_smul (weight s X.φ e))
    refine ⟨mex, ?_⟩
    have hstep := h.step_bound hp hK hg hCr l hil hmt b hb
    rw [← hBdef] at hstep
    have hw0 : ∀ e, 0 ≤ weight s X.φ e := weight_nonneg h.bump
    have hw1 : ∑ e, weight s X.φ e = 1 := sum_weight (hs := hs) h.bump l (h.legal l) h.side
    have hdB : 0 ≤ (d:ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB
    have havg := Lpb.average hp hw0 hw1 (fun e => (IH e).2) hdB
    have hsum := hstep.add hp havg hB hdB
    refine (hsum.mono (measurable_proj (h.measV t a₀) mex).norm (fun _ => norm_nonneg _)
      (ae_of_all _ fun z => ?_)).weaken (le_of_eq (by push_cast; ring))
    change ‖Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.excess i l.succ z b)‖ ≤
      ‖Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.step l z b)‖ +
        ∑ e, weight s X.φ e * ‖Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n)
          (X.excess i l.castSucc z (childOffset b e))‖
    rw [X.excess_succ i l hil]
    simp only [← projCLM_apply, map_add, map_sum, map_smul]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))))
    rw [norm_smul, Real.norm_of_nonneg (hw0 e)]

/-- The chord of the two runs at level `t` is cubic in the noise scale, P2:L5655–5659. -/
theorem Atoms.estimate (h : Atoms X μ i t a₀ p K g Cr) [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    (hK : 1 ≤ K) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hCr : 0 ≤ Cr) :
    Lpb μ p (fun z => ‖X.err t z a₀‖)
      ((48*Cr+118) * K^3 * (1 + ((t.val - i.val : ℕ) : ℝ))^3 * g^3) := by
  have hK0 : 0 ≤ K := by linarith
  have hlv : i.val ≤ t.val := h.level
  have ha₀ : a₀ ∈ desc s.L a₀ (t.val - t.val) := by
    rw [Nat.sub_self]
    exact Finset.mem_singleton_self _
  obtain ⟨mex, hex⟩ := h.projected hp hK hg hCr (t.val - i.val) t (by omega) le_rfl a₀ ha₀
  have hD := h.terminal hp hK0 hg
  have havg := h.average
  have hr3 : 1 ≤ 3*p := by linarith
  have hD3 : Lpb μ p (fun z => ‖X.err t z a₀‖ ^ 3)
      (((2 * ((t.val - i.val : ℕ) : ℝ) + 1) * (K*g)) ^ 3) := by
    refine Lpb.pow (n := 3) (by norm_num) ?_ (by positivity)
    rw [show p*((3:ℕ):ℝ) = 3*p by push_cast; ring]
    exact hD.exponent (by linarith)
  obtain ⟨lag, hlag⟩ : ∃ lag : ℝ, lag = ((t.val - i.val : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hlag] at hex hD3 ⊢
  have hlag0 : 0 ≤ lag := by rw [hlag]; exact Nat.cast_nonneg _
  have hcr : 0 ≤ 24*Cr+54 := by linarith
  have n1 : 0 ≤ lag * ((24*Cr+54) * K^3 * (lag+1)^2 * g^3) := by positivity
  have n2 : 0 ≤ K*g^4 := by positivity
  have hsum := ((hex.add hp havg n1 n2).const_mul (show (0:ℝ) ≤ 2 by norm_num)).add hp hD3
    (by positivity) (by positivity)
  have merr : Measurable fun z => X.err t z a₀ := (h.measV t a₀).sub (h.measV' t a₀)
  refine (hsum.mono merr.norm (fun _ => norm_nonneg _) (ae_of_all _ fun z => ?_)).weaken ?_
  · have key : ‖X.err t z a₀‖ ≤
        2 * ‖Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.err t z a₀)‖ +
          ‖X.err t z a₀‖ ^ 3 := by
      have h1 := (SpinChordProjection.proof s.n (X.V' t z (X.site t z a₀))
        (X.V t z (X.site t z a₀))).2
      have e : (X.V' t z (X.site t z a₀) : Amb s.n) - X.V t z (X.site t z a₀) =
          -X.err t z a₀ := (neg_sub _ _).symm
      simp only [e, norm_neg] at h1
      rwa [← projCLM_apply, map_neg, norm_neg, projCLM_apply] at h1
    have hsplit : Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.err t z a₀) =
        Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.excess i t z a₀) +
          Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (Cal.bumpAverage s hs true X.φ i t
            (fun y => (X.V i z y : Amb s.n) - (X.V' i z y : Amb s.n)) (X.site t z a₀)) := by
      simp only [← projCLM_apply, ← map_add, Sample.excess, sub_add_cancel]
    have hb : ‖Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.err t z a₀)‖ ≤
        ‖Bg.spinProj (X.V t z (X.site t z a₀) : Amb s.n) (X.excess i t z a₀)‖ +
          ‖Cal.bumpAverage s hs true X.φ i t
            (fun y => (X.V i z y : Amb s.n) - (X.V' i z y : Amb s.n)) (X.site t z a₀)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (Tools.spinProj_norm_le (X.V t z (X.site t z a₀)) _))
    linarith
  · have hg3 : 0 ≤ g^3 := pow_nonneg hg 3
    have hK3 : K ≤ K^3 := le_self_pow₀ hK (by norm_num)
    have h4 : K*g^4 ≤ (lag+1)^3 * (K^3 * g^3) := by
      have h5 : g^4 ≤ g^3 := pow_le_pow_of_le_one hg hg1 (by norm_num)
      have h6 : K*g^4 ≤ K^3 * g^3 := mul_le_mul hK3 h5 (pow_nonneg hg 4) (by positivity)
      exact h6.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
    have h7 : lag * ((24*Cr+54) * K^3 * (lag+1)^2 * g^3) ≤
        (24*Cr+54) * ((lag+1)^3 * (K^3 * g^3)) := by
      have h8 : lag * (lag+1)^2 ≤ (lag+1)^3 := by
        rw [pow_succ' (lag+1) 2]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h9 := mul_le_mul_of_nonneg_right h8
        (show 0 ≤ (24*Cr+54) * (K^3 * g^3) by positivity)
      linear_combination h9
    have h10 : ((2*lag+1) * (K*g))^3 ≤ 8 * ((lag+1)^3 * (K^3 * g^3)) := by
      have h11 : (2*lag+1)^3 ≤ (2*(lag+1))^3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have h12 := mul_le_mul_of_nonneg_right h11 (show 0 ≤ K^3 * g^3 by positivity)
      linear_combination h12
    rw [add_comm (1:ℝ) lag]
    linear_combination 2 * h7 + 2 * h4 + h10

end

end SigmaModel.TiltProjectedCoupling
