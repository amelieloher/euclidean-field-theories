module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.HSBound.Ibp
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.Haar05
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Taylor.Taylor26
import YMFlow.Lib.Taylor.Taylor28

/-!
# l.hs (Lemma 2.2, 02:129-151): variances as energies

From x.hssquare: `𝖷_f = ∂u`, `∂*𝖷_f = f - E f`, `d𝖷_f = 0` and the completion of the square
`var f - Q(𝖷) = E[(∂*𝖷 - f + E f)²] + E|d𝖷|²`, where `Q(𝖷) = 2E[f ∂*𝖷] - ⟨𝖷, H𝖷⟩`. Hence `Q ≤ var f`
with equality at `𝖷_f`; equality forces `∂*(𝖷 - 𝖷_f) = 0`, `d(𝖷 - 𝖷_f) = 0`, so `𝖷 = 𝖷_f` by the
coercivity of x.hsform. The coupled minimum is the same with `-𝖷`. The covariances are the variational
equation of x.hssquare; `𝖷_f = H⁻¹∂f` by the uniqueness of the witnesses and integration by parts for
`H¹` functions (`Ibp.lean`); the least energy by scaling (`Q(var f · 𝖷) ≤ var f`).

The helper files `Chart`, `Calc`, `Frame`, `Haar`, `Fields`, `Bochner`, `Law`, `Conv`, `Poly` are copies
of the helpers of the proof of x.hsform (namespace renamed); `Tools` collects lemmas copied from its
other helpers (uniqueness of the witnesses, projections onto `V_m`, linearity).
-/

public section

noncomputable section

open scoped Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSBound

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Algebra of the witnesses -/

omit [DecidableEq ι] in
private theorem twoNormSq_smul (c : ℝ) (G : HS.TwoForm ι N) :
    HS.twoNormSq (c • G) = c ^ 2 * HS.twoNormSq G := by
  unfold HS.twoNormSq
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

omit [DecidableEq ι] in
private theorem twoNormSq_neg (G : HS.TwoForm ι N) : HS.twoNormSq (-G) = HS.twoNormSq G := by
  unfold HS.twoNormSq
  simp only [Pi.neg_apply, neg_sq]

private theorem inFd_sub {μ : Measure (ι → SU N)} [IsFiniteMeasure μ]
    {X X' : (ι → SU N) → (ι → Lie N)} (h : HS.InFd μ X) (h' : HS.InFd μ X') :
    HS.InFd μ (X - X') := by
  have := Lib.Taylor.inFd_add h (Lib.Taylor.inFd_smul (-1) h')
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

private theorem inFd_neg {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)}
    (h : HS.InFd μ X) : HS.InFd μ (-X) := by
  simpa only [neg_one_smul] using Lib.Taylor.inFd_smul (-1) h

private theorem isDiv_neg {μ : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)}
    {g : (ι → SU N) → ℝ} (h : HS.IsDivergence μ X g) : HS.IsDivergence μ (-X) (-g) := by
  simpa only [neg_one_smul] using Lib.Taylor.isDiv_smul (-1) h

private theorem isExt_neg {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}
    (h : HS.IsExtDeriv X G) : HS.IsExtDeriv (-X) (-G) := by
  simpa only [neg_one_smul] using Lib.Taylor.isExt_smul (-1) h

omit [Fintype ι] [DecidableEq ι] in
private theorem integral_sub_mean {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ]
    {f : (ι → SU N) → ℝ} (hf : MemLp f 2 μ) : ∫ U, (f U - ∫ U', f U' ∂μ) ∂μ = 0 := by
  rw [integral_sub (hf.integrable one_le_two) (integrable_const _)]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- `E[(F - E F) h] = E[h F]` when `E h = 0`. -/
private theorem cov_eq {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] {F h : (ι → SU N) → ℝ}
    (hF : MemLp F 2 μ) (hh : MemLp h 2 μ) (h0 : ∫ U, h U ∂μ = 0) :
    ∫ U, (F U - ∫ U', F U' ∂μ) * h U ∂μ = ∫ U, h U * F U ∂μ := by
  simp_rw [sub_mul]
  rw [integral_sub (Lib.Haar.integrable_mul_L2 hF hh) ((hh.integrable one_le_two).const_mul _),
    integral_const_mul, h0, mul_zero, sub_zero]
  exact integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)

/-! ## The maximum of (e.varmax) -/

omit [DecidableEq ι] in
private theorem value_le {μ : Measure (ι → SU N)} {f g : (ι → SU N) → ℝ}
    {G : (ι → SU N) → HS.TwoForm ι N} {v c : ℝ}
    (h : v - 2 * ∫ U, f U * g U ∂μ + ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ =
      ∫ U, (g U - f U + c) ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ) :
    2 * ∫ U, f U * g U ∂μ - ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ ≤ v := by
  have h1 : 0 ≤ ∫ U, (g U - f U + c) ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg _
  have h2 : 0 ≤ ∫ U, HS.twoNormSq (G U) ∂μ := integral_nonneg fun U => Lib.Misc.twoNormSq_nonneg _
  linarith

/-- The energy of `𝖷 - 𝖷_f` vanishes when the square of x.hssquare does. -/
private theorem energy_diff_zero {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ]
    {f g : (ι → SU N) → ℝ} {G : (ι → SU N) → HS.TwoForm ι N} {X Xf : (ι → SU N) → (ι → Lie N)}
    {c : ℝ} (hf : MemLp f 2 μ) (hX : HS.InFd μ X) (hd : HS.IsDivergence μ X g)
    (he : HS.IsExtDeriv X G) (hG : MemLp G 2 μ) (hXf : HS.InFd μ Xf)
    (hdf : HS.IsDivergence μ Xf (fun U => f U - c)) (hef : HS.IsExtDeriv Xf 0)
    (h0 : ∫ U, (g U - f U + c) ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ = 0) :
    HS.energy μ (X - Xf) = 0 := by
  have I1 : Integrable (fun U => (g U - f U + c) ^ 2) μ := by
    have hm : MemLp (fun U => g U - f U + c) 2 μ := (hd.2.1.sub hf).add (memLp_const c)
    exact (memLp_two_iff_integrable_sq hm.1).1 hm
  have p1 : 0 ≤ ∫ U, (g U - f U + c) ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg _
  have p2 : 0 ≤ ∫ U, HS.twoNormSq (G U) ∂μ := integral_nonneg fun U => Lib.Misc.twoNormSq_nonneg _
  have a1 := (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg _) I1).1 (by linarith)
  have a2 := (integral_eq_zero_iff_of_nonneg (fun U => Lib.Misc.twoNormSq_nonneg _)
    (Lib.Haar.integrable_twoNormSq hG)).1 (by linarith)
  refine le_antisymm ?_ zero_le
  unfold HS.energy
  refine iInf_le_of_le (g - fun U => f U - c) (iInf_le_of_le (G - 0) (iInf_le_of_le
    ⟨inFd_sub hX hXf, Lib.Taylor.isDiv_sub hd hdf, Lib.Taylor.isExt_sub he hef, hG.sub MemLp.zero⟩ (le_of_eq ?_)))
  rw [← lintegral_zero (μ := μ)]
  refine lintegral_congr_ae ?_
  filter_upwards [a1, a2] with U h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at h1 h2 ⊢
  rw [show g U - (f U - c) = g U - f U + c by ring, h1, h2, add_zero, ENNReal.ofReal_zero]

/-- Uniqueness of the maximiser: `𝖷 - 𝖷_f` has energy `0`, hence vanishes (coercivity). -/
private theorem uniq (hCo : _root_.YMFlow.M2.HSForm.Coercive N) {μ : Measure (ι → SU N)}
    [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ)
    {f g : (ι → SU N) → ℝ} {G : (ι → SU N) → HS.TwoForm ι N} {X Xf : (ι → SU N) → (ι → Lie N)}
    {c : ℝ} (hf : MemLp f 2 μ) (hX : HS.InFd μ X) (hd : HS.IsDivergence μ X g)
    (he : HS.IsExtDeriv X G) (hG : MemLp G 2 μ) (hXf : HS.InFd μ Xf)
    (hdf : HS.IsDivergence μ Xf (fun U => f U - c)) (hef : HS.IsExtDeriv Xf 0)
    (h0 : ∫ U, (g U - f U + c) ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ = 0) : X =ᵐ[μ] Xf := by
  have hE := energy_diff_zero hf hX hd he hG hXf hdf hef h0
  obtain ⟨cc, hc, hcoer⟩ := hCo (max 1 (d.A / d.a)) (le_max_left _ _)
  have hAa : d.A ≤ max 1 (d.A / d.a) * d.a :=
    calc d.A = d.A / d.a * d.a := (div_mul_cancel₀ _ d.ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) d.ha.le
  have hY := inFd_sub hX hXf
  have h1 := hcoer ι μ d.w d.a d.A inferInstance d.ha hAa d.hw d.hb d.hμ (X - Xf) hY
  rw [hE, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  have hnn : 0 ≤ ∫ U, HS.vNormSq ((X - Xf) U) ∂μ := integral_nonneg fun U => Lib.Misc.vNormSq_nonneg _
  have hle : ∫ U, HS.vNormSq ((X - Xf) U) ∂μ ≤ 0 := by
    by_contra hlt
    linarith [mul_pos hc (not_le.1 hlt)]
  have hz := (integral_eq_zero_iff_of_nonneg (fun U => Lib.Misc.vNormSq_nonneg _)
    (Lib.Haar.integrable_vNormSq hY.2.1)).1 (le_antisymm hle hnn)
  filter_upwards [hz] with U hU
  exact sub_eq_zero.1 (Lib.Resolvent.vNormSq_eq_zero hU)

/-! ## `𝖷_f = H⁻¹∂f` -/

/-- For `f ∈ H¹(μ)` with weak gradient `𝖸_f`: `𝖷_f` solves `H𝖷 = 𝖸_f`. -/
private theorem isInverse_Xf {μ : Measure (ι → SU N)} [IsProbabilityMeasure μ] (hμ : HS.IsLaw μ)
    (d : Lib.Haar.LawData μ) {f : (ι → SU N) → ℝ} {Yf Xf : (ι → SU N) → (ι → Lie N)} {c : ℝ}
    (hf : MemLp f 2 μ) (hw : HS.IsWeakGrad f Yf) (hY : MemLp Yf 2 μ) (hFd : HS.InFd μ Xf)
    (hdiv : HS.IsDivergence μ Xf (fun U => f U - c)) (hext : HS.IsExtDeriv Xf 0)
    (hmean : ∀ (Z : (ι → SU N) → (ι → Lie N)) (gZ : (ι → SU N) → ℝ)
      (GZ : (ι → SU N) → HS.TwoForm ι N), HS.InFd μ Z → HS.IsDivergence μ Z gZ →
        HS.IsExtDeriv Z GZ → MemLp GZ 2 μ → ∫ U, gZ U ∂μ = 0) :
    HS.IsInverse μ Yf Xf := by
  refine ⟨hμ, hY, hFd, fun Z hZ gX GX gZ GZ hdX heX hGX hdZ heZ hGZ => ?_⟩
  have e1 := Lib.Haar.div_unique hdX hdiv
  have e2 : GX =ᵐ[μ] 0 := d.ac (Lib.Haar.ext_unique heX hext (d.memLp_haar hGX) MemLp.zero)
  rw [ibp d hf hw hY hdZ]
  calc ∫ U, (gX U * gZ U + HS.twoInner (GX U) (GZ U)) ∂μ = ∫ U, (f U - c) * gZ U ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [e1, e2] with U h1 h2
        rw [h1, h2]
        simp [HS.twoInner]
    _ = ∫ U, f U * gZ U ∂μ := by
        simp_rw [sub_mul]
        rw [integral_sub (Lib.Haar.integrable_mul_L2 hf hdZ.2.1) ((hdZ.2.1.integrable one_le_two).const_mul c),
          integral_const_mul, hmean Z gZ GZ hZ hdZ heZ hGZ, mul_zero, sub_zero]

/-! ## The least energy -/

/-- Every admissible `𝖷` has energy at least `1/var f`, with equality only at `𝖷_f/var f`. -/
private theorem energy_lb (hCo : _root_.YMFlow.M2.HSForm.Coercive N) {μ : Measure (ι → SU N)}
    [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ) {f : (ι → SU N) → ℝ}
    {Xf : (ι → SU N) → (ι → Lie N)} {c v : ℝ} (hf : MemLp f 2 μ) (hFd : HS.InFd μ Xf)
    (hdiv : HS.IsDivergence μ Xf (fun U => f U - c)) (hext : HS.IsExtDeriv Xf 0)
    (hsq : ∀ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
      (G : (ι → SU N) → HS.TwoForm ι N), HS.InFd μ X → HS.IsDivergence μ X g →
        HS.IsExtDeriv X G → MemLp G 2 μ →
        v - 2 * ∫ U, f U * g U ∂μ + ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ =
          ∫ U, (g U - f U + c) ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ)
    (hv : 0 < v) {X : (ι → SU N) → (ι → Lie N)} (hX : HS.InFd μ X) {g : (ι → SU N) → ℝ}
    (hg : HS.IsDivergence μ X g) (h1 : ∫ U, f U * g U ∂μ = 1) :
    ENNReal.ofReal (1 / v) ≤ HS.energy μ X ∧
      (HS.energy μ X = ENNReal.ofReal (1 / v) → X =ᵐ[μ] fun U => v⁻¹ • Xf U) := by
  obtain ⟨G, he, hG⟩ := hX.2.2.2
  set E := ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ with hEdef
  have I : Integrable (fun U => g U ^ 2 + HS.twoNormSq (G U)) μ :=
    ((memLp_two_iff_integrable_sq hg.2.1.1).1 hg.2.1).add (Lib.Haar.integrable_twoNormSq hG)
  have hE0 : 0 ≤ E := integral_nonneg fun U => add_nonneg (sq_nonneg _) (Lib.Misc.twoNormSq_nonneg _)
  have hEn : HS.energy μ X = ENNReal.ofReal E := by
    rw [Lib.Haar.energy_eq d hX hg he hG, ofReal_integral_eq_lintegral_ofReal I
      (Eventually.of_forall fun U => add_nonneg (sq_nonneg _) (Lib.Misc.twoNormSq_nonneg _))]
  have hq := hsq (v • X) (v • g) (v • G) (Lib.Taylor.inFd_smul v hX) (Lib.Taylor.isDiv_smul v hg) (Lib.Taylor.isExt_smul v he)
    (hG.const_smul v)
  have e1 : ∫ U, f U * (v • g) U ∂μ = v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (f _) v]
    rw [integral_const_mul, h1, mul_one]
  have e2 : ∫ U, ((v • g) U ^ 2 + HS.twoNormSq ((v • G) U)) ∂μ = v ^ 2 * E := by
    rw [hEdef, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, twoNormSq_smul]
    ring
  rw [e1, e2] at hq
  have p1 : 0 ≤ ∫ U, ((v • g) U - f U + c) ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg _
  have p2 : 0 ≤ ∫ U, HS.twoNormSq ((v • G) U) ∂μ := integral_nonneg fun U => Lib.Misc.twoNormSq_nonneg _
  have hvE : v ≤ v ^ 2 * E := by linarith
  have hlb : 1 / v ≤ E := by
    rw [div_le_iff₀ hv]
    by_contra h
    have h' := mul_lt_mul_of_pos_left (not_le.1 h) hv
    have e3 : v * (E * v) = v ^ 2 * E := by ring
    linarith
  refine ⟨hEn ▸ ENNReal.ofReal_le_ofReal hlb, fun heq => ?_⟩
  rw [hEn, ENNReal.ofReal_eq_ofReal_iff hE0 (by positivity)] at heq
  have hv2 : v ^ 2 * (1 / v) = v := by rw [sq, mul_assoc, mul_one_div_cancel hv.ne', mul_one]
  have h0 : ∫ U, ((v • g) U - f U + c) ^ 2 ∂μ + ∫ U, HS.twoNormSq ((v • G) U) ∂μ = 0 := by
    rw [← hq, heq, hv2]; ring
  have hu := uniq hCo d hf (Lib.Taylor.inFd_smul v hX) (Lib.Taylor.isDiv_smul v hg) (Lib.Taylor.isExt_smul v he)
    (hG.const_smul v) hFd hdiv hext h0
  filter_upwards [hu] with U hU
  simp only [Pi.smul_apply] at hU
  rw [← hU, smul_smul, inv_mul_cancel₀ hv.ne', one_smul]

/-- The least energy (`var f > 0`), attained exactly at `𝖷_f / var f`. -/
private theorem least_energy (hCo : _root_.YMFlow.M2.HSForm.Coercive N) {μ : Measure (ι → SU N)}
    [IsProbabilityMeasure μ] (d : Lib.Haar.LawData μ) {f : (ι → SU N) → ℝ}
    {Xf : (ι → SU N) → (ι → Lie N)} {c v : ℝ} (hv : v = ∫ U, (f U - c) ^ 2 ∂μ)
    (hf : MemLp f 2 μ) (hFd : HS.InFd μ Xf)
    (hdiv : HS.IsDivergence μ Xf (fun U => f U - c)) (hext : HS.IsExtDeriv Xf 0)
    (hsq2 : ∀ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
      (G : (ι → SU N) → HS.TwoForm ι N), HS.InFd μ X → HS.IsDivergence μ X g →
        HS.IsExtDeriv X G → MemLp G 2 μ →
        v - 2 * ∫ U, f U * g U ∂μ + ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ =
          ∫ U, (g U - f U + c) ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ)
    (hfe : ∫ U, f U * (f U - c) ∂μ = v) (hvpos : 0 < v) :
    HS.leastEnergy μ f = ENNReal.ofReal (1 / v) ∧
      HS.InFd μ (fun U => v⁻¹ • Xf U) ∧
      HS.IsDivergence μ (fun U => v⁻¹ • Xf U) (fun U => v⁻¹ * (f U - c)) ∧
      ∫ U, f U * (v⁻¹ * (f U - c)) ∂μ = 1 ∧
      HS.energy μ (fun U => v⁻¹ • Xf U) = ENNReal.ofReal (1 / v) ∧
      ∀ X : (ι → SU N) → (ι → Lie N), HS.InFd μ X →
        (∃ g, HS.IsDivergence μ X g ∧ ∫ U, f U * g U ∂μ = 1) →
        HS.energy μ X = ENNReal.ofReal (1 / v) → X =ᵐ[μ] fun U => v⁻¹ • Xf U := by
  have t0 : HS.twoNormSq (0 : HS.TwoForm ι N) = 0 := by simp [HS.twoNormSq]
  have hfc : MemLp (fun U => f U - c) 2 μ := hf.sub (memLp_const c)
  have hE0d : HS.IsDivergence μ (fun U => v⁻¹ • Xf U) (fun U => v⁻¹ * (f U - c)) :=
    Lib.Taylor.isDiv_smul v⁻¹ hdiv
  have hE0f : HS.InFd μ (fun U => v⁻¹ • Xf U) := Lib.Taylor.inFd_smul v⁻¹ hFd
  have hE0e : HS.IsExtDeriv (fun U => v⁻¹ • Xf U) 0 := by
    have h := Lib.Taylor.isExt_smul v⁻¹ hext
    rw [smul_zero] at h
    exact h
  have h1 : ∫ U, f U * (v⁻¹ * (f U - c)) ∂μ = 1 := by
    simp only [mul_left_comm (f _) v⁻¹]
    rw [integral_const_mul, hfe, inv_mul_cancel₀ hvpos.ne']
  have hEn : HS.energy μ (fun U => v⁻¹ • Xf U) = ENNReal.ofReal (1 / v) := by
    have I : Integrable (fun U => (v⁻¹ * (f U - c)) ^ 2 +
        HS.twoNormSq ((0 : (ι → SU N) → HS.TwoForm ι N) U)) μ := by
      simp only [Pi.zero_apply, t0, add_zero, mul_pow]
      exact ((memLp_two_iff_integrable_sq hfc.1).1 hfc).const_mul _
    rw [Lib.Haar.energy_eq d hE0f hE0d hE0e MemLp.zero, ← ofReal_integral_eq_lintegral_ofReal I
      (Eventually.of_forall fun U => add_nonneg (sq_nonneg _) (Lib.Misc.twoNormSq_nonneg _))]
    congr 1
    simp only [Pi.zero_apply, t0, add_zero, mul_pow]
    rw [integral_const_mul, ← hv]
    field_simp
  have hlb := fun (X : (ι → SU N) → (ι → Lie N)) (hX : HS.InFd μ X) (g : (ι → SU N) → ℝ)
    (hg : HS.IsDivergence μ X g) (h1' : ∫ U, f U * g U ∂μ = 1) => energy_lb hCo d hf hFd hdiv hext hsq2 hvpos hX hg h1'
  refine ⟨le_antisymm ?_ ?_, hE0f, hE0d, h1, hEn, fun X hX ⟨g, hg, hg1⟩ heq =>
    (hlb X hX g hg hg1).2 heq⟩
  · exact iInf_le_of_le _ (iInf_le_of_le ⟨hE0f, _, hE0d, h1⟩ hEn.le)
  · exact le_iInf fun X => le_iInf fun ⟨hX, g, hg, hg1⟩ => (hlb X hX g hg hg1).1

/-- The coupled minimum (e.cgm): `-var f`, attained exactly at `-𝖷_f`. -/
private theorem coupled (hCo : _root_.YMFlow.M2.HSForm.Coercive N) {μ : Measure (ι → SU N)}
    [IsProbabilityMeasure μ] (hμ : HS.IsLaw μ) (d : Lib.Haar.LawData μ) {f : (ι → SU N) → ℝ}
    {Xf : (ι → SU N) → (ι → Lie N)} {c v : ℝ} (hf : MemLp f 2 μ) (hFd : HS.InFd μ Xf)
    (hdiv : HS.IsDivergence μ Xf (fun U => f U - c)) (hext : HS.IsExtDeriv Xf 0)
    (hsq2 : ∀ (X : (ι → SU N) → (ι → Lie N)) (g : (ι → SU N) → ℝ)
      (G : (ι → SU N) → HS.TwoForm ι N), HS.InFd μ X → HS.IsDivergence μ X g →
        HS.IsExtDeriv X G → MemLp G 2 μ →
        v - 2 * ∫ U, f U * g U ∂μ + ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ =
          ∫ U, (g U - f U + c) ^ 2 ∂μ + ∫ U, HS.twoNormSq (G U) ∂μ)
    (hval : 2 * ∫ U, f U * (f U - c) ∂μ -
      ∫ U, ((f U - c) ^ 2 + HS.twoNormSq (0 : HS.TwoForm ι N)) ∂μ = v) :
    IsLeast (HS.coupledValues μ f) (-v) ∧ HS.IsCoupledMinimiser μ f (-Xf) ∧
      ∀ X : (ι → SU N) → (ι → Lie N), HS.IsCoupledMinimiser μ f X → X =ᵐ[μ] -Xf := by
  have hcval : ∫ U, ((-(fun U => f U - c)) U ^ 2 + HS.twoNormSq ((0 : (ι → SU N) → HS.TwoForm ι N) U))
      ∂μ + 2 * ∫ U, f U * (-(fun U => f U - c)) U ∂μ = -v := by
    simp only [Pi.neg_apply, neg_sq, mul_neg, integral_neg, Pi.zero_apply]
    linarith
  have hext' : HS.IsExtDeriv (-Xf) 0 := by simpa only [neg_zero] using isExt_neg hext
  have hleast : IsLeast (HS.coupledValues μ f) (-v) := by
    refine ⟨⟨-Xf, -(fun U => f U - c), 0, inFd_neg hFd, isDiv_neg hdiv, hext', MemLp.zero,
      hcval.symm⟩, ?_⟩
    rintro r ⟨X, g, G, hX, hd, he, hG, rfl⟩
    have h := value_le (hsq2 (-X) (-g) (-G) (inFd_neg hX) (isDiv_neg hd) (isExt_neg he) hG.neg)
    simp only [Pi.neg_apply, neg_sq, mul_neg, integral_neg, twoNormSq_neg] at h
    linarith
  -- the minimisers are `-𝖷_f`
  have hminU : ∀ X : (ι → SU N) → (ι → Lie N), HS.IsCoupledMinimiser μ f X → X =ᵐ[μ] -Xf := by
    rintro X ⟨-, -, g, G, hX, hd, he, hG, hl⟩
    have e := hl.unique hleast
    have h := hsq2 (-X) (-g) (-G) (inFd_neg hX) (isDiv_neg hd) (isExt_neg he) hG.neg
    simp only [Pi.neg_apply, neg_sq, mul_neg, integral_neg, twoNormSq_neg] at h
    have hu := uniq hCo d hf (inFd_neg hX) (isDiv_neg hd) (isExt_neg he) hG.neg hFd hdiv hext
      (by simp only [Pi.neg_apply, twoNormSq_neg]; linarith)
    filter_upwards [hu] with U hU
    simp only [Pi.neg_apply] at hU ⊢
    rw [← hU, neg_neg]
  exact ⟨hleast, ⟨hμ, hf, -(fun U => f U - c), 0, inFd_neg hFd, isDiv_neg hdiv, hext', MemLp.zero,
    hcval ▸ hleast⟩, hminU⟩

/-! ## Lemma l.hs -/

/-- **Lemma l.hs** (Variances as energies). -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M2.HSForm.Stmt N) → (_root_.YMFlow.M2.HSSquare.Stmt N) →
    _root_.YMFlow.M2.HSBound.Stmt N := by
  intro N hForm hSq ι _ _ μ hμ f hf
  haveI := hμ.1
  obtain ⟨d⟩ := Lib.Haar.IsLaw.data hμ
  obtain ⟨⟨u, Xf, hu, hwu, -, hvar, hFd, hdiv, hext⟩, hsq⟩ := hSq ι μ hμ f hf
  have hCo := hForm.2.2.1
  have hInv := hForm.2.2.2.2.1
  have hSm := hForm.2.2.2.2.2.2
  dsimp only
  set c := ∫ U', f U' ∂μ with hc
  set v := ∫ U, (f U - c) ^ 2 ∂μ with hv
  have hsq2 := fun X g G hX hd he hG => (hsq X g G hX hd he hG).2
  have t0 : HS.twoNormSq (0 : HS.TwoForm ι N) = 0 := by simp [HS.twoNormSq]
  -- the value at `𝖷_f`
  have hval : 2 * ∫ U, f U * (f U - c) ∂μ -
      ∫ U, ((f U - c) ^ 2 + HS.twoNormSq (0 : HS.TwoForm ι N)) ∂μ = v := by
    have h := hsq2 Xf (fun U => f U - c) 0 hFd hdiv hext MemLp.zero
    have e : ∀ U, (f U - c - f U + c) ^ 2 = 0 := fun U => by ring
    simp only [Pi.zero_apply, t0, add_zero, e, integral_zero] at h ⊢
    linarith
  have hfe : ∫ U, f U * (f U - c) ∂μ = v := by
    simp only [t0, add_zero] at hval
    linarith
  obtain ⟨hleast, hmz, hminU⟩ := coupled hCo hμ d hf hFd hdiv hext hsq2 hval
  -- `𝖷_f = H⁻¹∂f`
  have hmean := fun Z gZ GZ hZ hdZ heZ hGZ => (hsq Z gZ GZ hZ hdZ heZ hGZ).1
  have hinv : ∀ Yf : (ι → SU N) → (ι → Lie N), HS.IsWeakGrad f Yf → MemLp Yf 2 μ →
      HS.IsInverse μ Yf Xf ∧ ∀ X, HS.IsInverse μ Yf X → X =ᵐ[μ] Xf := fun Yf hw hY =>
    have hI := isInverse_Xf hμ d hf hw hY hFd hdiv hext hmean
    ⟨hI, fun X hX => (hInv ι μ hμ Yf hY).2 X Xf hX hI⟩
  have hfc : MemLp (fun U => f U - c) 2 μ := hf.sub (memLp_const c)
  have hm0 : ∫ U, (f U - c) ∂μ = 0 := integral_sub_mean hf
  refine ⟨Xf, ⟨u, hu, hwu⟩, hFd, hdiv, hext,
    ⟨⟨Xf, fun U => f U - c, 0, hFd, hdiv, hext, MemLp.zero, hval.symm⟩,
      fun r ⟨X, g, G, hX, hd, he, hG, hr⟩ => hr ▸ value_le (hsq2 X g G hX hd he hG)⟩,
    hval, fun X g G hX hd he hG hQ => ?_, hleast, hleast.csInf_eq,
    hmz, hminU, fun F Y hF hw hY => ?_, fun F hF => ?_, hinv,
    fun hs => hinv _ (hSm ι μ hμ f hs).2.2 (hSm ι μ hμ f hs).2.1, fun hvpos => ?_⟩
  · -- uniqueness of the maximiser
    have h := hsq2 X g G hX hd he hG
    exact uniq hCo d hf hX hd he hG hFd hdiv hext (by linarith)
  · -- covariances, `F ∈ H¹`
    refine (cov_eq hF hfc hm0).trans ((hvar F Y hF hw hY).symm.trans ?_)
    exact integral_congr_ae (Eventually.of_forall fun U =>
      Finset.sum_congr rfl fun e _ => real_inner_comm _ _)
  · -- covariances, smooth `F`
    refine (cov_eq (hSm ι μ hμ F hF).1 hfc hm0).trans ?_
    refine (integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)).trans ?_
    exact (hdiv.2.2 F hF).symm
  · exact least_energy hCo d hv hf hFd hdiv hext hsq2 hfe hvpos

end YMFlow.M2.Proofs.HSBound
