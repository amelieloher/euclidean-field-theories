module

public import SigmaModel.Proofs.Lift.FlatKinetic.JetBounds
public import SigmaModel.Defs.Exp.Step
import SigmaModel.Proofs.Loc.ActionDerivative.Jets

/-! Quadratic projection and chart errors in `FarPrediction` (L1390–L1395). -/

public section

namespace SigmaModel.FarPrediction

open ContinuousLinearMap LiftFlatProof
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {z : E} {a b c : ℝ}

theorem jet_inner {f g : E → Amb n}
    (hf : PointJets 8 z a f) (hg : PointJets 8 z b g) :
    PointJets 8 z (256 * a * b) (fun v => inner ℝ (f v) (g v)) := by
  have hb : ‖innerSL ℝ (E := Amb n)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one (by intro v; simp)
  change PointJets 8 z (256 * a * b) (fun v => (innerSL ℝ (f v)) (g v))
  simpa only [show (2 : ℝ) ^ 8 = 256 by norm_num] using hf.bilinear hg (innerSL ℝ) hb

theorem jet_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {g : E → F}
    (hf : PointJets 8 z a f) (hg : PointJets 8 z b g) :
    PointJets 8 z (256 * a * b) (fun v => f v • g v) := by
  have hb : ‖lsmul ℝ ℝ (E := F)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    apply opNorm_le_bound _ (by positivity)
    intro w
    simp [norm_smul]
  simpa only [show (2 : ℝ) ^ 8 = 256 by norm_num, lsmul_apply] using
    hf.bilinear hg (lsmul ℝ ℝ) hb

/-- A tangent projection has bounded jets when its two arguments do. -/
theorem jet_tang {f g : E → Amb n} (hf : PointJets 8 z a f) (hg : PointJets 8 z b g) :
    PointJets 8 z ((1 + 65536 * a ^ 2) * b) (fun v => tang (f v) (g v)) := by
  have h := hg.sub (jet_smul (jet_inner hf hg) hf)
  unfold tang
  exact h.weaken (by ring_nf; exact le_rfl)

/-- Changing a unit reference spin in the tangent projection costs a relative argument. -/
theorem jet_tang_sub {f e g : E → Amb n} (hf : PointJets 8 z a f)
    (he : PointJets 8 z a e) (hg : PointJets 8 z b g)
    (hd : PointJets 8 z c (fun v => f v - e v)) :
    PointJets 8 z (131072 * a * b * c)
      (fun v => tang (f v) (g v) - tang (e v) (g v)) := by
  have h₁ := jet_smul (jet_inner hd hg) hf
  have h₂ := jet_smul (jet_inner he hg) hd
  have h := h₁.add h₂
  have h' := h.smul (-1)
  have heq : (fun v => tang (f v) (g v) - tang (e v) (g v)) =
      fun v => (-1 : ℝ) • (inner ℝ (f v - e v) (g v) • f v +
        inner ℝ (e v) (g v) • (f v - e v)) := by
    funext v
    simp only [tang, inner_sub_left, sub_smul, smul_sub, neg_smul, one_smul]
    abel
  rw [heq]
  exact h'.weaken (by rw [abs_neg, abs_one, one_mul]; ring_nf; exact le_rfl)

/-- The normal component of a relative spin is quadratic. -/
theorem jet_radial {f e : E → Sph n} (he : PointJets 8 z a (fun v => (e v : Amb n)))
    (hd : PointJets 8 z b (fun v => (f v : Amb n) - e v)) :
    PointJets 8 z (32768 * a * b ^ 2)
      (fun v => ((f v : Amb n) - e v) - tang (e v : Amb n) ((f v : Amb n) - e v)) := by
  have h := jet_smul ((jet_inner hd hd).smul (-1 / 2)) he
  have hEq : (fun v => ((f v : Amb n) - e v) - tang (e v : Amb n) ((f v : Amb n) - e v)) =
      fun v => ((-1 / 2 : ℝ) • inner ℝ ((f v : Amb n) - e v) ((f v : Amb n) - e v)) •
        (e v : Amb n) := by
    funext v
    have hn₁ : ‖(f v : Amb n)‖ = 1 := by simp
    have hn₂ : ‖(e v : Amb n)‖ = 1 := by simp
    have hi : inner ℝ (e v : Amb n) ((f v : Amb n) - e v) =
        (-1 / 2 : ℝ) • inner ℝ ((f v : Amb n) - e v) ((f v : Amb n) - e v) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        norm_sub_sq_real, hn₁, hn₂, real_inner_comm (f v : Amb n)]
      rw [smul_eq_mul]
      ring
    simp only [tang, sub_sub_cancel, hi]
  rw [hEq]
  exact h.weaken (by norm_num; ring_nf; exact le_rfl)

private noncomputable def chartRatio (t : ℝ) : ℝ := -(√(1 - t) + 1)⁻¹

private theorem chartRatio_smooth {t : ℝ} (ht : t < 1) :
    ContDiffAt ℝ 8 chartRatio t := by
  have hs : ContDiffAt ℝ 8 (fun v : ℝ => √(1 - v)) t :=
    (contDiffAt_const.sub contDiffAt_id).sqrt (by linarith : 1 - t ≠ 0)
  exact ((hs.add contDiffAt_const).inv (by positivity)).neg

private theorem chartRatio_identity {t : ℝ} (ht : t ≤ 1) :
    chartRatio t * t = √(1 - t) - 1 := by
  unfold chartRatio
  have h : √(1 - t) + 1 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr ht)]

/-- The graph chart differs from the parent plus tangent vector by a quadratic jet. -/
theorem chart_error : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
      {f : E → Sph n} {w : E → Amb n} {z : E} {a b : ℝ}, b ≤ 1 / 16 →
    PointJets 8 z a (fun v => (f v : Amb n)) → PointJets 8 z b w →
    (∀ v, inner ℝ (f v : Amb n) (w v) = 0) →
    PointJets 8 z (C * a * b ^ 2)
      (fun v => (chartSpin (f v) (w v) : Amb n) - ((f v : Amb n) + w v)) := by
  obtain ⟨C, hC, hc⟩ := compact_jets (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 4)) 8
    (f := chartRatio) (fun t ht => chartRatio_smooth (by linarith [ht.2]))
  refine ⟨256 ^ 3 * 40320 * C, by positivity, ?_⟩
  intro E _ _ n f w z a b hb hf hw htan
  have hbw : 0 ≤ b := hw.nonneg
  let t (v : E) := inner ℝ (w v) (w v)
  have ht : PointJets 8 z (256 * b * b) t := jet_inner hw hw
  have htz : t z ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    have hval := hw.bound 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at hval
    dsimp [t]
    rw [real_inner_self_eq_norm_sq]
    constructor
    · positivity
    · nlinarith [norm_nonneg (w z)]
  have hsmall : 256 * b * b ≤ 1 := by nlinarith
  have hr : PointJets 8 z (40320 * C) (chartRatio ∘ t) := by
    have hs := chartRatio_smooth (t := t z) (by linarith [htz.2])
    refine ⟨hs.comp z ht.smooth, fun j hj => ?_⟩
    have hj' : (j : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
    refine (LocDerivative.norm_comp_at (ht.smooth.of_le hj') (hs.of_le hj')
      (C := C) (B := 1) (fun i hi => hc i (hi.trans hj) _ htz)
      (fun i _ hi => (ht.bound i (hi.trans hj)).trans (by simpa using hsmall))).trans ?_
    have hjf : (j.factorial : ℝ) ≤ 40320 := by exact_mod_cast Nat.factorial_le hj
    simpa using mul_le_mul_of_nonneg_right hjf (by linarith)
  have h := jet_smul (jet_smul hr ht) hf
  have he : (fun v => ((chartRatio ∘ t) v • t v) • (f v : Amb n)) =ᶠ[𝓝 z]
      (fun v => (chartSpin (f v) (w v) : Amb n) - ((f v : Amb n) + w v)) := by
    have hval := hw.bound 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at hval
    filter_upwards [hw.smooth.continuousAt.norm.eventually_lt continuousAt_const
      (show ‖w z‖ < 1 by linarith)] with v hv
    have htan' : tang (f v : Amb n) (w v) = w v := by simp [tang, htan]
    have hsq : t v ≤ 1 := by
      dsimp [t]
      rw [real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg (w v)]
    have hb' : ‖tang (f v : Amb n) (w v)‖ ≤ 1 := by simpa [htan'] using hv.le
    have hc' : (chartSpin (f v) (w v) : Amb n) =
        √(1 - ‖w v‖ ^ 2) • (f v : Amb n) + w v := by
      rw [chartSpin, dite_eq_left hb']
      change √(1 - ‖tang (f v : Amb n) (w v)‖ ^ 2) • (f v : Amb n) +
        tang (f v : Amb n) (w v) = _
      rw [htan']
    rw [hc']
    simp only [Function.comp_apply, smul_eq_mul]
    rw [chartRatio_identity hsq]
    dsimp [t]
    rw [real_inner_self_eq_norm_sq, sub_smul, one_smul]
    abel
  refine ⟨h.smooth.congr_of_eventuallyEq he.symm, fun j hj => ?_⟩
  rw [← (he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (h.bound j hj).trans (by ring_nf; exact le_rfl)

end SigmaModel.FarPrediction
