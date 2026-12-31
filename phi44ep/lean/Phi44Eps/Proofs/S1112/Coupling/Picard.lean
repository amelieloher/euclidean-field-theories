module

public import Phi44Eps.Proofs.S1112.Coupling.Moments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Picard iteration for the equations of the observations, in moments

Paper `paper/phi44eps.tex`, lines 3975–4012. In the units of the length the equation of the observation is
`X_ℓ(x) = N_ℓ(x) + ∫_ℓ^∞ ℓ^β s^{-β-1} B_s(X_s)(x) ds` with `β = (3+α)/2`. If `B_s` is Lipschitz in the moments with a constant `κ ≤ 3β/4`, then the iterates have uniform moments and converge at a geometric rate
(`Drift.nm_iter_le`, `Drift.nm_iter_sub_le`), and they converge to every solution with bounded moments (`Drift.nm_sub_iter_le`).
The same argument is used for the lattice and for `ℝ³`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

/-! ### Differences of sums and integrals -/

/-- No summability is needed: if `a - b` is summable, then `a` and `b` are both summable or both not. -/
theorem enorm_tsum_sub_le {ι : Type*} (a b : ι → ℝ) : ‖∑' i, a i - ∑' i, b i‖ₑ ≤ ∑' i, ‖a i - b i‖ₑ := by
  by_cases h : ∑' i, ‖a i - b i‖ₑ = ⊤
  · rw [h]; exact le_top
  have hs : Summable fun i => a i - b i := .of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 h)
  by_cases ha : Summable a
  · have hb : Summable b := by simpa using ha.sub hs
    rw [← ha.tsum_sub hb]
    exact enorm_tsum_le_tsum_enorm
  · have hb : ¬ Summable b := fun hb => ha (by simpa using hs.add hb)
    simp [tsum_eq_zero_of_not_summable ha, tsum_eq_zero_of_not_summable hb]

/-- No integrability is needed, as for sums. -/
theorem enorm_integral_sub_le {T : Type*} [MeasurableSpace T] {μ : Measure T} {f g : T → ℝ} (h : AEStronglyMeasurable (fun t => f t - g t) μ) :
    ‖∫ t, f t ∂μ - ∫ t, g t ∂μ‖ₑ ≤ ∫⁻ t, ‖f t - g t‖ₑ ∂μ := by
  by_cases ht : ∫⁻ t, ‖f t - g t‖ₑ ∂μ = ⊤
  · rw [ht]; exact le_top
  have hs : Integrable (fun t => f t - g t) μ := ⟨h, lt_top_iff_ne_top.2 ht⟩
  by_cases hf : Integrable f μ
  · have hg : Integrable g μ := (hf.sub hs).congr (.of_forall fun t => by simp)
    rw [← integral_sub hf hg]
    exact enorm_integral_le_lintegral_enorm _
  · have hg : ¬ Integrable g μ := fun hg => hf ((hs.add hg).congr (.of_forall fun t => by simp))
    simp [integral_undef hf, integral_undef hg]

/-! ### The weight -/

/-- `ℓ^β s^{-β-1}` for `s > ℓ`. -/
@[expose] noncomputable def wt (β l s : ℝ) : ℝ := if l < s then l ^ β * s ^ (-β - 1) else 0

theorem measurable_wt (β : ℝ) : Measurable fun p : ℝ × ℝ => wt β p.1 p.2 :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ((measurable_fst.pow_const β).mul (measurable_snd.pow_const _)) measurable_const

theorem wt_nonneg {β l : ℝ} (hl : 0 < l) (s : ℝ) : 0 ≤ wt β l s := by
  unfold wt
  split_ifs with h
  · have := hl.trans h
    positivity
  · exact le_rfl

theorem lintegral_wt {β l : ℝ} (hβ : 0 < β) (hl : 0 < l) : ∫⁻ s, ENNReal.ofReal (wt β l s) = ENNReal.ofReal (1 / β) := by
  have e : (fun s => ENNReal.ofReal (wt β l s)) = (Ioi l).indicator fun s => ENNReal.ofReal (l ^ β * s ^ (-β - 1)) := by
    ext s
    by_cases h : l < s <;> simp [wt, h]
  have h1 : -β - 1 < -1 := by linarith
  rw [e, lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt h1 hl).const_mul _)]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt h1 hl, sub_add_cancel, neg_div_neg_eq, ← mul_div_assoc, ← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have := hl.trans hs
    positivity

/-- The mean of a bounded function with the weight. -/
theorem lintegral_wt_mul_le {β l : ℝ} (hβ : 0 < β) (hl : 1 ≤ l) {f : ℝ → ℝ≥0∞} {D : ℝ≥0∞} (h : ∀ s, 1 ≤ s → f s ≤ D) :
    ∫⁻ s, ENNReal.ofReal (wt β l s) * f s ≤ ENNReal.ofReal (1 / β) * D := by
  have hm : Measurable fun s => ENNReal.ofReal (wt β l s) := ((measurable_wt β).comp measurable_prodMk_left).ennreal_ofReal
  rw [← lintegral_wt hβ (one_pos.trans_le hl), ← lintegral_mul_const _ hm]
  refine lintegral_mono fun s => ?_
  by_cases h' : l < s
  · exact mul_le_mul_right (h s (hl.trans h'.le)) _
  · simp [wt, h']

/-! ### The iteration -/

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}

/-- Joint measurability in the length, the sample and the point. -/
@[expose] def JM (X : ℝ → Ω → E → ℝ) : Prop := Measurable fun p : (ℝ × Ω) × E => X p.1.1 p.1.2 p.2

/-- The drift of a jointly measurable random field is jointly measurable. -/
@[expose] def DM (Ω : Type*) [MeasurableSpace Ω] (B : ℝ → (E → ℝ) → E → ℝ) : Prop := ∀ X : ℝ → Ω → E → ℝ, JM X → JM fun s ω => B s (X s ω)

/-- One step of the iteration. -/
@[expose] noncomputable def step (β : ℝ) (B : ℝ → (E → ℝ) → E → ℝ) (N X : ℝ → Ω → E → ℝ) : ℝ → Ω → E → ℝ := fun l ω x =>
  N l ω x + ∫ s, wt β l s * B s (X s ω) x

/-- The iterates, from zero. -/
@[expose] noncomputable def iter (β : ℝ) (B : ℝ → (E → ℝ) → E → ℝ) (N : ℝ → Ω → E → ℝ) : ℕ → ℝ → Ω → E → ℝ
  | 0 => fun _ _ _ => 0
  | n + 1 => step β B N (iter β B N n)

theorem JM.field {X : ℝ → Ω → E → ℝ} (h : JM X) : Measurable fun p : ℝ × Ω => X p.1 p.2 :=
  Measurable.of_eval fun _ => Measurable.comp h measurable_prodMk_right

theorem JM.at {X : ℝ → Ω → E → ℝ} (h : JM X) (l : ℝ) : Measurable (X l) := h.field.comp measurable_prodMk_left

theorem JM.pt {X : ℝ → Ω → E → ℝ} (h : JM X) (l : ℝ) (x : E) : Measurable fun ω => X l ω x := (measurable_pi_apply x).comp (h.at l)

theorem JM.step {β : ℝ} {B : ℝ → (E → ℝ) → E → ℝ} (hB : DM Ω B) {N X : ℝ → Ω → E → ℝ} (hN : JM N) (hX : JM X) : JM (step β B N X) := by
  have h1 : Measurable fun q : ((ℝ × Ω) × E) × ℝ => wt β q.1.1.1 q.2 * B q.2 (X q.2 q.1.1.2) q.1.2 :=
    ((measurable_wt β).comp (measurable_fst.fst.fst.prodMk measurable_snd)).mul
      (Measurable.comp (hB X hX) ((measurable_snd.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd))
  exact Measurable.fun_add hN h1.stronglyMeasurable.integral_prod_right.measurable

theorem JM.iter {β : ℝ} {B : ℝ → (E → ℝ) → E → ℝ} (hB : DM Ω B) {N : ℝ → Ω → E → ℝ} (hN : JM N) (n : ℕ) : JM (iter β B N n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact JM.step hB hN ih

/-- The moments of order `b` of `X`, at all lengths `s ≥ 1` and all points, are at most `A`. -/
@[expose] def NmLe (P : Measure Ω) (b : ℝ) (X : ℝ → Ω → E → ℝ) (A : ℝ≥0∞) : Prop := ∀ s, 1 ≤ s → ∀ x, nm P b (fun ω => ‖X s ω x‖ₑ) ≤ A

/-- The field is almost surely in `𝒢` at every length `s ≥ 1`. -/
@[expose] def Good (P : Measure Ω) (𝒢 : Set (E → ℝ)) (X : ℝ → Ω → E → ℝ) : Prop := ∀ s, 1 ≤ s → ∀ᵐ ω ∂P, X s ω ∈ 𝒢

/-- The drift is Lipschitz in the moments, with the constant `κ`, on fields in `𝒢`. -/
structure Drift (P : Measure Ω) (𝒢 : Set (E → ℝ)) (κ : ℝ) (B : ℝ → (E → ℝ) → E → ℝ) : Prop where
  meas : DM Ω B
  zero_mem : (0 : E → ℝ) ∈ 𝒢
  zero : ∀ s x, 1 ≤ s → B s 0 x = 0
  lip : ∀ s, 1 ≤ s → ∀ b, 1 ≤ b → ∀ f f' : Ω → E → ℝ, Measurable f → Measurable f' → (∀ᵐ ω ∂P, f ω ∈ 𝒢) → (∀ᵐ ω ∂P, f' ω ∈ 𝒢) → ∀ δ : ℝ≥0∞,
    (∀ x, nm P b (fun ω => ‖f ω x - f' ω x‖ₑ) ≤ δ) → ∀ x, nm P b (fun ω => ‖B s (f ω) x - B s (f' ω) x‖ₑ) ≤ ENNReal.ofReal κ * δ

variable {β κ : ℝ} {𝒢 : Set (E → ℝ)} {B : ℝ → (E → ℝ) → E → ℝ} {N X X' : ℝ → Ω → E → ℝ} {b : ℝ}

/-- Integrals with the weight, in the moments. -/
theorem nm_integral_wt_sub_le [SFinite P] (hβ : 0 < β) (hb : 1 ≤ b) {F F' : ℝ → Ω → ℝ} (hF : Measurable fun p : ℝ × Ω => F p.1 p.2) (hF' : Measurable fun p : ℝ × Ω => F' p.1 p.2)
    {D : ℝ≥0∞} (h : ∀ s, 1 ≤ s → nm P b (fun ω => ‖F s ω - F' s ω‖ₑ) ≤ D) {l : ℝ} (hl : 1 ≤ l) :
    nm P b (fun ω => ‖(∫ s, wt β l s * F s ω) - ∫ s, wt β l s * F' s ω‖ₑ) ≤ ENNReal.ofReal (1 / β) * D := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have hw : Measurable fun p : ℝ × Ω => wt β l p.1 := (measurable_wt β).comp (measurable_const.prodMk measurable_fst)
  have hd : Measurable fun p : ℝ × Ω => F p.1 p.2 - F' p.1 p.2 := hF.sub hF'
  have h1 (ω : Ω) : ‖(∫ s, wt β l s * F s ω) - ∫ s, wt β l s * F' s ω‖ₑ ≤ ∫⁻ s, ENNReal.ofReal (wt β l s) * ‖F s ω - F' s ω‖ₑ := by
    refine (enorm_integral_sub_le ?_).trans_eq (lintegral_congr fun s => ?_)
    · have hw' : Measurable fun s => wt β l s := (measurable_wt β).comp measurable_prodMk_left
      have a1 : Measurable fun s => wt β l s * F s ω := hw'.mul (hF.comp measurable_prodMk_right)
      have a2 : Measurable fun s => wt β l s * F' s ω := hw'.mul (hF'.comp measurable_prodMk_right)
      have this : Measurable fun s => wt β l s * F s ω - wt β l s * F' s ω := a1.sub a2
      exact this.aestronglyMeasurable
    · rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg (wt_nonneg (one_pos.trans_le hl) s)]
  refine (nm_mono hb0 h1).trans ((nm_lintegral_le hb (F := fun p : ℝ × Ω => ENNReal.ofReal (wt β l p.1) * ‖F p.1 p.2 - F' p.1 p.2‖ₑ) (hw.ennreal_ofReal.mul hd.enorm)).trans ?_)
  refine le_trans (lintegral_mono fun s => ?_) (lintegral_wt_mul_le hβ hl h)
  have h2 : Measurable fun ω => ‖F s ω - F' s ω‖ₑ := (hd.comp measurable_prodMk_left).enorm
  exact (nm_const_mul (P := P) hb0 (ENNReal.ofReal (wt β l s)) h2).le

theorem Drift.nm_step_sub_le [SFinite P] (h : Drift P 𝒢 κ B) (hβ : 0 < β) (hκ : κ / β ≤ 3 / 4) (hb : 1 ≤ b) (hX : JM X) (hX' : JM X') (hg : Good P 𝒢 X) (hg' : Good P 𝒢 X') {δ : ℝ≥0∞}
    (hd : NmLe P b (fun s ω x => X s ω x - X' s ω x) δ) :
    NmLe P b (fun l ω x => (∫ s, wt β l s * B s (X s ω) x) - ∫ s, wt β l s * B s (X' s ω) x) (ENNReal.ofReal (3 / 4) * δ) := by
  intro l hl x
  have h1 := nm_integral_wt_sub_le (P := P) hβ hb (F := fun s ω => B s (X s ω) x) (F' := fun s ω => B s (X' s ω) x) (Measurable.comp (h.meas X hX) measurable_prodMk_right)
    (Measurable.comp (h.meas X' hX') measurable_prodMk_right) (fun s hs => h.lip s hs b hb _ _ (hX.at s) (hX'.at s) (hg s hs) (hg' s hs) δ (hd s hs) x) hl
  refine h1.trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rwa [one_div_mul_eq_div]

theorem quarter_add (M : ℝ≥0∞) : M + ENNReal.ofReal (3 / 4) * (4 * M) = 4 * M := by
  have h : ENNReal.ofReal (3 / 4) * 4 = 3 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [← mul_assoc, h]
  nth_rewrite 1 [← one_mul M]
  rw [← add_mul]
  norm_num

/-- The fields stay in `𝒢` after one step. -/
@[expose] def Keeps (P : Measure Ω) (𝒢 : Set (E → ℝ)) (β : ℝ) (B : ℝ → (E → ℝ) → E → ℝ) (N : ℝ → Ω → E → ℝ) : Prop :=
  ∀ X : ℝ → Ω → E → ℝ, JM X → Good P 𝒢 X → (∀ b, 1 ≤ b → ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ NmLe P b X A) → Good P 𝒢 (step β B N X)

theorem Drift.nm_step_le [SFinite P] (h : Drift P 𝒢 κ B) (hβ : 0 < β) (hκ : κ / β ≤ 3 / 4) (hb : 1 ≤ b) (hN : JM N) (hX : JM X) (hg : Good P 𝒢 X) {M : ℝ≥0∞} (hM : NmLe P b N M)
    (hA : NmLe P b X (4 * M)) : NmLe P b (step β B N X) (4 * M) := by
  intro l hl x
  have hb0 : 0 < b := one_pos.trans_le hb
  have h0 : Good P 𝒢 (fun (_ : ℝ) (_ : Ω) => (0 : E → ℝ)) := fun s _ => .of_forall fun _ => h.zero_mem
  have h1 := h.nm_step_sub_le hβ hκ hb hX (X' := fun _ _ => 0) measurable_const hg h0 (δ := 4 * M) (by simpa using hA) l hl x
  have h2 : ∫ s, wt β l s * B s (0 : E → ℝ) x = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun s => ?_)
    by_cases hs : l < s
    · simp [h.zero s x (hl.trans hs.le)]
    · simp [wt, hs]
  have hS : Measurable fun ω => ∫ s, wt β l s * B s (X s ω) x := by
    have := (JM.step (β := β) (N := fun _ _ _ => 0) h.meas measurable_const hX).pt l x
    simpa only [step, zero_add] using this
  have h3 : nm P b (fun ω => ‖step β B N X l ω x‖ₑ) ≤ nm P b (fun ω => ‖N l ω x‖ₑ + ‖∫ s, wt β l s * B s (X s ω) x‖ₑ) :=
    nm_mono hb0 fun ω => enorm_add_le _ _
  refine h3.trans ((nm_add_le hb (hN.pt l x).enorm hS.enorm).trans ((add_le_add (hM l hl x) ?_).trans_eq (quarter_add M)))
  simpa only [h2, sub_zero] using h1

variable {M : ℝ → ℝ≥0∞}

/-- The iterates are in `𝒢` and have uniform moments. -/
theorem Drift.nm_iter_le [SFinite P] (h : Drift P 𝒢 κ B) (hβ : 0 < β) (hκ : κ / β ≤ 3 / 4) (hN : JM N) (hk : Keeps P 𝒢 β B N) (hMt : ∀ b, 1 ≤ b → M b ≠ ⊤) (hM : ∀ b, 1 ≤ b → NmLe P b N (M b)) (n : ℕ) :
    Good P 𝒢 (iter β B N n) ∧ ∀ b, 1 ≤ b → NmLe P b (iter β B N n) (4 * M b) := by
  induction n with
  | zero =>
    refine ⟨fun s _ => .of_forall fun _ => h.zero_mem, fun b hb s _ x => ?_⟩
    simp [iter, nm_zero (one_pos.trans_le hb)]
  | succ n ih =>
    exact ⟨hk _ (JM.iter h.meas hN n) ih.1 fun b hb => ⟨4 * M b, ENNReal.mul_ne_top (by simp) (hMt b hb), ih.2 b hb⟩,
      fun b hb => h.nm_step_le hβ hκ hb hN (JM.iter h.meas hN n) ih.1 (hM b hb) (ih.2 b hb)⟩

/-- The iterates converge at a geometric rate. -/
theorem Drift.nm_iter_sub_le [SFinite P] (h : Drift P 𝒢 κ B) (hβ : 0 < β) (hκ : κ / β ≤ 3 / 4) (hN : JM N) (hk : Keeps P 𝒢 β B N) (hMt : ∀ b, 1 ≤ b → M b ≠ ⊤) (hM : ∀ b, 1 ≤ b → NmLe P b N (M b))
    (hb : 1 ≤ b) (n : ℕ) : NmLe P b (fun s ω x => iter β B N (n + 1) s ω x - iter β B N n s ω x) (ENNReal.ofReal (3 / 4) ^ n * (4 * M b)) := by
  induction n with
  | zero => simpa [iter] using (h.nm_iter_le hβ hκ hN hk hMt hM 1).2 b hb
  | succ n ih =>
    have h1 := h.nm_step_sub_le hβ hκ hb (JM.iter h.meas hN (n + 1)) (JM.iter h.meas hN n) (h.nm_iter_le hβ hκ hN hk hMt hM (n + 1)).1 (h.nm_iter_le hβ hκ hN hk hMt hM n).1 ih
    intro l hl x
    have h2 := h1 l hl x
    rw [pow_succ', mul_assoc]
    refine le_of_eq_of_le ?_ h2
    refine congrArg (nm P b) (funext fun ω => ?_)
    simp only [iter, step, add_sub_add_left_eq_sub]

/-- The iterates converge to every solution with bounded moments. -/
theorem Drift.nm_sub_iter_le [SFinite P] (h : Drift P 𝒢 κ B) (hβ : 0 < β) (hκ : κ / β ≤ 3 / 4) (hN : JM N) (hk : Keeps P 𝒢 β B N) (hMt : ∀ b, 1 ≤ b → M b ≠ ⊤) (hM : ∀ b, 1 ≤ b → NmLe P b N (M b))
    (hb : 1 ≤ b) (hX : JM X) (hg : Good P 𝒢 X) {A : ℝ≥0∞} (hA : NmLe P b X A) (hs : ∀ l, 1 ≤ l → ∀ x, ∀ᵐ ω ∂P, X l ω x = step β B N X l ω x) (n : ℕ) :
    NmLe P b (fun s ω x => X s ω x - iter β B N n s ω x) (ENNReal.ofReal (3 / 4) ^ n * A) := by
  induction n with
  | zero => simpa [iter] using hA
  | succ n ih =>
    have h1 := h.nm_step_sub_le hβ hκ hb hX (JM.iter h.meas hN n) hg (h.nm_iter_le hβ hκ hN hk hMt hM n).1 ih
    intro l hl x
    have h2 := h1 l hl x
    rw [pow_succ', mul_assoc]
    refine le_of_eq_of_le (nm_congr_ae ((hs l hl x).mono fun ω hω => ?_)) h2
    simp only [hω, iter, step, add_sub_add_left_eq_sub]

end Phi44Eps.Proofs.ObsCoupling
