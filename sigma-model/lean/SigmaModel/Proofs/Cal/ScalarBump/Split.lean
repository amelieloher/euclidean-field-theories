module

public import SigmaModel.Proofs.Cal.ScalarBump.Ratio
public import SigmaModel.Proofs.Cal.ScalarBump.Fluctuation

/-!
# The split on the level of the cancellation, for `CalScalarBump`

P2:L5120–5124: a run from the end has the same lower levels as a run restarted on the level `w`,
with controlled bonds there; the average of `U_i - lambda v_i` is the average of the centred
field plus the average of its conditional mean.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

theorem isProb_restart (hE : E.Valid r) (w : Fin (s.J+1)) (ν : Measure (Level s true w))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (E.restart w ν) := by
  have := hE.2.2.2.1.2.2.2.2.2.2.1 w
  unfold Reference.restart
  infer_instance

/-- Functions of the levels up to `w` have equal norms under laws with equal prefixes. -/
theorem eLpNorm_prefix {μ ν : Measure (Run s true)} {w : Fin (s.J+1)}
    (h : μ.map (Run.prefix w) = ν.map (Run.prefix w)) {G : Type*} [NormedAddCommGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {F : Prefix s true w → G} (hF : Measurable F) (p : ℝ≥0∞) :
    eLpNorm (fun z => F (z.prefix w)) p μ = eLpNorm (fun z => F (z.prefix w)) p ν := by
  have h1 (μ : Measure (Run s true)) :
      eLpNorm F p (μ.map (Run.prefix w)) = eLpNorm (fun z => F (z.prefix w)) p μ :=
    eLpNorm_map_measure hF.aestronglyMeasurable (measurable_prefix w).aemeasurable
  rw [← h1 μ, ← h1 ν, h]

theorem decay_noise {H CL bJ bw : ℝ} (hH : 1 ≤ H) (hCL : 0 ≤ CL) (hbJ : H ≤ bJ) {d : ℕ}
    (hbw0 : 0 < bw) (hbw : bw ≤ CL * (H + d)) :
    (1/2 : ℝ)^d * spinNoise bJ ≤ √(CL * H) * spinNoise bw := by
  have h1 : spinNoise bJ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (hH.trans hbJ))
  have h4 : H + (d : ℝ) ≤ H * 4^d := by
    have h5 : (1 : ℝ) + d ≤ 4^d := by
      have := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) d
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      norm_num at this
      linarith
    have h6 : (d : ℝ) ≤ H * d := le_mul_of_one_le_left (Nat.cast_nonneg d) hH
    have h7 := mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hH)
    linarith
  have h2 : √bw ≤ √(CL * H) * 2^d := by
    have h3 : √((4 : ℝ)^d) = 2^d := by
      rw [show (4 : ℝ)^d = (2^d)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Real.sqrt_sq (by positivity)]
    rw [← h3, ← Real.sqrt_mul (mul_nonneg hCL (zero_le_one.trans hH))]
    refine Real.sqrt_le_sqrt (hbw.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 hCL
  refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
  have hsq : 0 < √bw := Real.sqrt_pos.2 hbw0
  unfold spinNoise
  rw [← div_eq_mul_inv, le_div_iff₀ hsq]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← mul_pow]
  norm_num

/-- The bonds on a level are the same for the run from the end and for the restarted run. -/
theorem bondLp_restart (hE : E.Valid r) (hsupp : StepSupport E r)
    (ν : Measure (Level s true (Fin.last s.J)))
    (hν : Cal.Supported ν (levelSupport D r.t true (Fin.last s.J))) (w : Fin (s.J+1)) (q : ℝ≥0) :
    bondLp true w hs (E.restart w ((E.fromEnd ν).map (Run.v w))) q =
      bondLp true w hs (E.fromEnd ν) q := by
  let := s.levelNeZero hs true w
  unfold bondLp
  congr 1
  funext e
  have hm : Measurable (fun pr : Prefix s true w => chord (pr.2 ⟨w, le_rfl⟩) e) := by
    unfold chord
    fun_prop
  exact congrArg ENNReal.toReal
    (eLpNorm_prefix (end_restart hE hsupp ν hν w) hm (q : ℝ≥0∞)).symm

/-- The bond moments on an intermediate level of a run from the end, P2:L4998, L5109. -/
theorem start_bond (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) (hH : 1 ≤ s.H)
    (ν : Measure (Level s true (Fin.last s.J)))
    (hν : Cal.Supported ν (levelSupport D r.t true (Fin.last s.J))) (w : Fin (s.J+1))
    {q : ℝ≥0} {Cb Ce : ℝ} (hCe : 0 ≤ Ce) (hb : BondsAt E r q Cb)
    (he : bondLp true (Fin.last s.J) hs (E.fromEnd ν) q ≤
      Ce * spinNoise (D.b (Fin.last s.J).val)) :
    bondLp true w hs (E.restart w ((E.fromEnd ν).map (Run.v w))) q ≤
      (Cb + Ce * √(r.CL * s.H)) * spinNoise (D.b w.val) := by
  rw [bondLp_restart hE hsupp ν hν w q]
  have h : bondLp true w hs (E.fromEnd ν) q ≤ Cb * spinNoise (D.b w.val) +
      (1/2 : ℝ)^((Fin.last s.J).val - w.val) * bondLp true (Fin.last s.J) hs (E.fromEnd ν) q :=
    (hb (Fin.last s.J) ν hν).1 w (Fin.le_last w)
  refine h.trans ?_
  rw [add_mul]
  refine add_le_add le_rfl ?_
  have hw : 0 < D.b w.val := zero_lt_one.trans_le (hH.trans (clock hr hE w).1)
  have hdec := decay_noise (d := depth w) hH (CL_pos hr).le
    (clock hr hE (Fin.last s.J)).1 hw (clock hr hE w).2.2
  have hd : (Fin.last s.J).val - w.val = depth w := rfl
  rw [hd]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hdec hCe

theorem measurable_bumpAverage {α : Type*} [MeasurableSpace α] {i j : Fin (s.J+1)}
    {f : α → s.LevelSite true i → Amb s.n} (hf : ∀ x, Measurable (fun a => f a x))
    (y : s.LevelSite true j) : Measurable (fun a => bumpAverage s hs true r.φ i j (f a) y) := by
  let := s.levelNeZero hs true i
  unfold bumpAverage
  exact Finset.measurable_sum _ fun x _ =>
    (continuous_const_smul (bumpWeight s hs true r.φ i j y x)).measurable.comp (hf x)

theorem bumpAverage_add {i j : Fin (s.J+1)} (f g : s.LevelSite true i → Amb s.n)
    (y : s.LevelSite true j) :
    bumpAverage s hs true r.φ i j (fun x => f x + g x) y =
      bumpAverage s hs true r.φ i j f y + bumpAverage s hs true r.φ i j g y := by
  let := s.levelNeZero hs true i
  unfold bumpAverage
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => smul_add _ _ _

/-- The field `U_i - lambda v_i`, averaged to the level `w`. -/
theorem Zfield_eq {i w : Fin (s.J+1)} (lam : ℝ) (x : s.LevelSite true w) (z : Run s true) :
    Zfield D r i w lam x z = bumpAverage s hs true r.φ i w
      (fun x => z.U D i x - lam • (z.v i x : Amb s.n)) x := by
  let := s.levelNeZero hs true i
  unfold Zfield fq fv bumpAverage
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [smul_comm lam, ← smul_sub]
  rfl

/-- The average of `U_i - lambda v_i` split on the level `w`. -/
theorem average_split {i w j : Fin (s.J+1)} (hiw : i ≤ w) (hwj : w ≤ j) (lam : ℝ)
    (m : s.LevelSite true w → Amb s.n) (y : s.LevelSite true j) (z : Run s true) :
    bumpAverage s hs true r.φ i j (fun x => z.U D i x - lam • (z.v i x : Amb s.n)) y =
      bumpAverage s hs true r.φ w j (fun x => Zfield D r i w lam x z - m x) y +
        bumpAverage s hs true r.φ w j m y := by
  have h : (fun x => Zfield D r i w lam x z) = fun x => bumpAverage s hs true r.φ i w
      (fun x => z.U D i x - lam • (z.v i x : Amb s.n)) x :=
    funext fun x => Zfield_eq lam x z
  rw [← bumpAverage_add]
  simp only [sub_add_cancel]
  rw [h, average_comp (hs := hs) r.φ hiw hwj]

/-- The average of the conditional mean, from the cancellation lemma. -/
theorem mean_le (hr : r.Valid) (hE : E.Valid r) {i w j : Fin (s.J+1)} (hwj : w ≤ j) {lam C : ℝ}
    {p : ℝ≥0} (hp : 1 ≤ p) (μ : Measure (Run s true))
    (h : fieldLpLe μ p (fun z x => test E r i lam w x (z.v w)) C) (y : s.LevelSite true j) :
    eLpNorm (fun z => bumpAverage s hs true r.φ w j
        (fun x => G0 E r i w x (z.v w) - lam • G1 E r i w x (z.v w)) y) p μ ≤
      ENNReal.ofReal C := by
  have hp' : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  refine eLpNorm_bumpAverage_le (hs := hs) (E := E) (r := r) (μ := μ) (p := (p : ℝ≥0∞))
    (c := ENNReal.ofReal C) hr hE hwj hp'
    (fun (z : Run s true) (x : s.LevelSite true w) =>
      G0 E r i w x (z.v w) - lam • G1 E r i w x (z.v w)) (fun x => ?_) y
  obtain ⟨hmem, hle⟩ := h x
  have hm : Measurable (fun z : Run s true =>
      G0 E r i w x (z.v w) - lam • G1 E r i w x (z.v w)) :=
    ((measurable_G0 i w x).sub ((measurable_G1 i w x).const_smul lam)).comp (measurable_v w)
  have heq : eLpNorm (fun z => G0 E r i w x (z.v w) - lam • G1 E r i w x (z.v w)) p μ =
      eLpNorm (fun z => test E r i lam w x (z.v w)) p μ :=
    eLpNorm_congr_norm_ae hm.aestronglyMeasurable hmem.aestronglyMeasurable
      (ae_of_all _ fun z => (norm_test i w lam x (z.v w)).symm)
  rw [heq, ← ENNReal.ofReal_toReal (hmem : eLpNorm _ _ _ < ∞).ne]
  exact ENNReal.ofReal_le_ofReal hle

/-- The average of the centred field, from the bound under every fixed start. -/
theorem centred_le (hE : E.Valid r) {i w j : Fin (s.J+1)} (lam : ℝ) {p : ℝ≥0} (hp : p ≠ 0)
    (ν : Measure (Level s true w)) (hν : Cal.Supported ν (levelSupport D r.t true w))
    (y : s.LevelSite true j) {C : ℝ≥0∞}
    (h : ∀ W ∈ levelSupport D r.t true w, eLpNorm (fun z => bumpAverage s hs true r.φ w j
      (fun x => Zfield D r i w lam x z - (G0 E r i w x W - lam • G1 E r i w x W)) y)
        p (E.givenV w W) ≤ C) :
    eLpNorm (fun z => bumpAverage s hs true r.φ w j (fun x => Zfield D r i w lam x z -
      (G0 E r i w x (z.v w) - lam • G1 E r i w x (z.v w))) y) p (E.restart w ν) ≤ C := by
  have := hν.1
  have := hE.2.2.2.1.2.2.2.2.2.2.1 w
  have hm : Measurable (fun z : Run s true => bumpAverage s hs true r.φ w j
      (fun x => Zfield D r i w lam x z -
        (G0 E r i w x (z.v w) - lam • G1 E r i w x (z.v w))) y) :=
    measurable_bumpAverage (fun x => (measurable_Z i w lam x).sub
      (((measurable_G0 i w x).sub ((measurable_G1 i w x).const_smul lam)).comp
        (measurable_v w))) y
  refine eLpNorm_bind_le ν (E.givenV w) hm.stronglyMeasurable hp ?_
  have hae : ∀ᵐ W ∂ν, W ∈ levelSupport D r.t true w := mem_ae_iff.2 hν.2
  filter_upwards [hae] with W hW
  refine (eLpNorm_congr_ae ?_).trans_le (h W hW)
  filter_upwards [givenV_ae hE w W hW] with z hz
  simp only [hz.1]

/-- The averaged error has the same norm for the run from the end and the restarted run. -/
theorem error_restart (hE : E.Valid r) (hsupp : StepSupport E r)
    (ν : Measure (Level s true (Fin.last s.J)))
    (hν : Cal.Supported ν (levelSupport D r.t true (Fin.last s.J))) {i w j : Fin (s.J+1)}
    (hiw : i ≤ w) (lam : ℝ) (y : s.LevelSite true j) (p : ℝ≥0∞) :
    eLpNorm (fun z => bumpAverage s hs true r.φ i j
        (fun x => z.U D i x - lam • (z.v i x : Amb s.n)) y) p (E.fromEnd ν) =
      eLpNorm (fun z => bumpAverage s hs true r.φ i j
        (fun x => z.U D i x - lam • (z.v i x : Amb s.n)) y) p
        (E.restart w ((E.fromEnd ν).map (Run.v w))) := by
  set F : Prefix s true w → Amb s.n := fun pr => bumpAverage s hs true r.φ i j
    (fun x => (D.b i.val)^(-spinNu s.n 1) • (s.β^spinNu s.n 1 •
      Cal.average s hs true 0 i (fun x => (pr.1 x : Amb s.n)) x) -
        lam • (pr.2 ⟨i, hiw⟩ x : Amb s.n)) y with hF
  have hFm : Measurable F := by
    refine measurable_bumpAverage (fun x => ?_) y
    have : Continuous (fun pr : Prefix s true w =>
        (D.b i.val)^(-spinNu s.n 1) • (s.β^spinNu s.n 1 •
          Cal.average s hs true 0 i (fun x => (pr.1 x : Amb s.n)) x) -
            lam • (pr.2 ⟨i, hiw⟩ x : Amb s.n)) := by
      unfold Cal.average
      fun_prop
    exact this.measurable
  exact eLpNorm_prefix (end_restart hE hsupp ν hν w) hFm p

/-- The fluctuation bound beats `b^(-M)` after the extra averages. -/
theorem gain_bound {b bw Cw C4 Cv M0 M a CL : ℝ} {n P m : ℕ} (hb : 0 ≤ b) (hbw0 : 0 ≤ bw)
    (hbw : bw ≤ CL^2 * b) (hCw : 0 ≤ Cw) (hCv : 0 ≤ Cv) (hM0 : 0 ≤ M0) (ha : 0 ≤ a)
    (h : (√((Cw * ((n : ℝ) * (9 * ((|C4| + 1)^2 * (Cv * (CL^2)^P * 3^P)))) + 1) * b^(P : ℝ) *
      (1/2 : ℝ)^m)) ^ a ≤ b^(-M)) :
    (√(Cw * (n * (9 * ((|C4| + 1)^2 * (Cv * bw^P * 3^P)))) * (1/2 : ℝ)^m)) ^ a *
      M0 ^ (1 - a) ≤ M0 ^ (1 - a) * b^(-M) := by
  rw [mul_comm (M0 ^ (1 - a))]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM0 _)
  refine le_trans (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) ha) h
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hpow : bw^P ≤ (CL^2)^P * b^P := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hbw0 hbw P
  rw [Real.rpow_natCast, add_mul, one_mul]
  refine le_add_of_le_of_nonneg ?_ (pow_nonneg hb _)
  calc Cw * ((n : ℝ) * (9 * ((|C4| + 1)^2 * (Cv * bw^P * 3^P))))
      ≤ Cw * ((n : ℝ) * (9 * ((|C4| + 1)^2 * (Cv * ((CL^2)^P * b^P) * 3^P)))) := by
        gcongr
    _ = _ := by ring

end SigmaModel.CalScalarBump
