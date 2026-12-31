module

public import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Given
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Phi44Eps.Proofs.S20.Identity.Smoothing
import Phi44Eps.Proofs.S20.Identity.Tame
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The function `F⁺` as a mean over the path

Paper `paper/phi44eps.tex`, line 8721. `total B F` is `F(h_{-1}) + ∑ₓ w̄(x)(ψ(x) - ψ̄(x))` as a functional of the path in `C([0,1])`. It is in the class of line 8660 (`exists_polyLip_total`), and `F⁺(k)` is its mean over `L k + V` for every `k`
(`next_eq_mean`): the three terms of `next` are compared by `PathData.eq_mean`, and the integral over the levels is exchanged with the mean. The part with `ψ` is differentiated twice under the mean, and the part with `ψ̄` is a function of `h_0`, so its
mean given `h_{K-1}` is smooth. So `F⁺` is in the class of functions that are differentiated twice (`isTame_next`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerIdentity

open LowerChainPath

variable {B : LowerBlock}

/-! ### The class of line 8660 -/

theorem polyLip_comp {X : Type} {E : Type*} [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (X → ℝ) → ℝ} (hf : PolyLipschitz f) (M : E →L[ℝ] (X → ℝ)) :
    ∃ (C : ℝ) (m : ℕ), PolyLip C m fun q => f (M q) := by
  obtain ⟨C, m, hC, -, h⟩ := growth_of_polyLipschitz hf
  have hM := norm_nonneg M
  refine ⟨C * (1 + ‖M‖) ^ m * ‖M‖, m, by positivity, fun x y => (h _ _).trans ?_⟩
  have h1 : 1 + ‖M x‖ + ‖M y‖ ≤ (1 + ‖M‖) * (1 + ‖x‖ + ‖y‖) := by
    nlinarith [M.le_opNorm x, M.le_opNorm y, norm_nonneg x, norm_nonneg y]
  have h2 : ‖M x - M y‖ ≤ ‖M‖ * ‖x - y‖ := by
    rw [← map_sub]
    exact M.le_opNorm _
  calc _ ≤ C * ((1 + ‖M‖) * (1 + ‖x‖ + ‖y‖)) ^ m * (‖M‖ * ‖x - y‖) := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem polyLip_sub {E : Type*} [NormedAddCommGroup E] {f g : E → ℝ} {C D : ℝ} {m n : ℕ} (hf : PolyLip C m f) (hg : PolyLip D n g) : PolyLip (C + D) (m + n) fun q => f q - g q := by
  have h1 := hf.1
  have h2 := hg.1
  refine ⟨by positivity, fun x y => ?_⟩
  have h3 : 1 ≤ 1 + ‖x‖ + ‖y‖ := by linarith [norm_nonneg x, norm_nonneg y]
  have e : f x - g x - (f y - g y) = (f x - f y) - (g x - g y) := by ring
  rw [e]
  calc _ ≤ |f x - f y| + |g x - g y| := abs_sub _ _
    _ ≤ C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖ + D * (1 + ‖x‖ + ‖y‖) ^ n * ‖x - y‖ := add_le_add (hf.2 x y) (hg.2 x y)
    _ ≤ C * (1 + ‖x‖ + ‖y‖) ^ (m + n) * ‖x - y‖ + D * (1 + ‖x‖ + ‖y‖) ^ (m + n) * ‖x - y‖ := by
      gcongr
      · exact Nat.le_add_right m n
      · exact Nat.le_add_left n m
    _ = _ := by ring

theorem polyLipschitz_sum {X : Type} {ι : Type*} [Fintype X] (s : Finset ι) {f : ι → (X → ℝ) → ℝ} (h : ∀ i ∈ s, PolyLipschitz (f i)) : PolyLipschitz fun k => ∑ i ∈ s, f i k := by
  classical
  have h0 : PolyLipschitz fun _ : X → ℝ => (0 : ℝ) := ⟨0, 0, fun x y => by simp⟩
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    have h1 := polyLipschitz_sub (h a (Finset.mem_insert_self a s)) (polyLipschitz_sub h0 (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    refine (funext fun k => ?_ : (fun k => ∑ i ∈ insert a s, f i k) = _) ▸ h1
    rw [Finset.sum_insert ha]
    ring

/-! ### The functional of the path -/

/-- `F(h_{-1}) + ∑ₓ w̄(x)(ψ(x) - ψ̄(x))` as a functional of the path. -/
@[expose] noncomputable def total (B : LowerBlock) (F : B.Fld → ℝ) (q : C(unitInterval, TorusSite B.N → ℝ)) : ℝ := F (evalAt B (-1) q) + B.added F fun t => evalAt B t q

/-- The part of `total` that is differentiated twice. -/
private noncomputable def smooth (B : LowerBlock) (F : B.Fld → ℝ) (q : C(unitInterval, TorusSite B.N → ℝ)) : ℝ :=
  F (evalAt B (-1) q) + ∑ x, B.wbar F (evalAt B 0 q) x * B.psi (fun t => evalAt B t q) x

private noncomputable def rough (B : LowerBlock) (F : B.Fld → ℝ) (k : B.Fld) : ℝ := ∑ x, B.wbar F k x * B.psiBar k x

private theorem total_eq (F : B.Fld → ℝ) (q : C(unitInterval, TorusSite B.N → ℝ)) : total B F q = smooth B F q - rough B F (evalAt B 0 q) := by
  simp only [total, smooth, rough, LowerBlock.added, mul_sub, Finset.sum_sub_distrib]
  ring

theorem psi_congr (hε : 0 < B.ε) {p p' : ℝ → B.Fld} (h : ∀ t ∈ Icc 0 B.last, p t = p' t) (x : TorusSite B.N) : B.psi p x = B.psi p' x := by
  rw [LowerBlock.psi, LowerBlock.psi]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (last_nonneg hε)] at ht
  rw [h t ht]

theorem total_of_path (hε : 0 < B.ε) (F : B.Fld → ℝ) {q : C(unitInterval, TorusSite B.N → ℝ)} {p : ℝ → B.Fld} (h : ∀ t ∈ Icc (-1) B.last, evalAt B t q = p t) :
    total B F q = F (p (-1)) + B.added F p := by
  have hl := last_nonneg (B := B) hε
  rw [total, h (-1) ⟨le_rfl, by linarith⟩, LowerBlock.added, LowerBlock.added]
  simp only [h 0 ⟨by norm_num, hl⟩, psi_congr hε fun t ht => h t ⟨by linarith [ht.1], ht.2⟩]

theorem isTame_u (t : ℝ) (x : TorusSite B.N) : IsTame fun k : B.Fld => B.u t k x := by
  simp only [u_apply]
  exact isTame_sum _ fun y _ => (isTame_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite B.N => ℝ) y)).const_mul _

section

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {F : B.Fld → ℝ} (hF : IsTrialFunction F)
include hε hε1 hr hF

private theorem isTame_smooth : IsTame (smooth B F) :=
  ((isTame_of_isTrialFunction hF).comp_clm (evalAt B (-1))).add (isTame_sum _ fun x _ => ((isTame_wbar hε hε1 hr hF x).comp_clm (evalAt B 0)).mul (isTame_psi hε hε1 hr x))

private theorem polyLipschitz_term (hg : IsFerroParam B.g (-B.lam)) (x : TorusSite B.N) : PolyLipschitz fun k => B.wbar F k x * B.psiBar k x :=
  polyLipschitz_mul (isTame_wbar hε hε1 hr hF x).isTrialFunction.polyLipschitz (polyLipschitz_psiBar hε hε1 hg hr x)

theorem exists_polyLip_total (hg : IsFerroParam B.g (-B.lam)) : ∃ (C : ℝ) (m : ℕ), PolyLip C m (total B F) := by
  obtain ⟨C, m, h1⟩ := (isTame_smooth hε hε1 hr hF).polyLip
  obtain ⟨D, n, h2⟩ := polyLip_comp (polyLipschitz_sum Finset.univ fun x _ => polyLipschitz_term hε hε1 hr hF hg x) (evalAt B 0)
  exact ⟨_, _, (funext (total_eq F) : total B F = _) ▸ polyLip_sub h1 h2⟩

end

/-! ### The three terms of `F⁺` -/

section

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
  (hch : B.IsChain φ H P) {L : B.Fld →L[ℝ] C(unitInterval, TorusSite B.N → ℝ)} {V : Ω → C(unitInterval, TorusSite B.N → ℝ)} (hd : PathData B P H L V)
include hε hε1 hg hr hch hd

/-- `back s (K-1) f` is a mean over the path, for every `k`. -/
theorem back_eq_mean {s : ℝ} (hs : s ∈ Icc (-1) B.last) {f : B.Fld → ℝ} (hf : PolyLipschitz f) (k : B.Fld) : B.back s B.last f k = ∫ v, f (evalAt B s (L k + v)) ∂P.map V := by
  obtain ⟨C, m, h⟩ := polyLip_comp hf (evalAt B s)
  obtain ⟨C', m', -, hc, hb, -⟩ := exists_growth hf
  have _hν := isProbabilityMeasure_gaussian (torusWindowMatrix B.N B.ε (B.len s) ⊤ -
    torusWindowMatrix B.N B.ε (B.len s) ⊤ * (torusWindowMatrix B.N B.ε (B.len B.last) ⊤)⁻¹ * torusWindowMatrix B.N B.ε (B.len s) ⊤)
  obtain ⟨D, n, hD⟩ := polyLip_comp hf (ContinuousLinearMap.id ℝ B.Fld)
  have hG : PolyLipschitz (B.back s B.last f) := polyLipschitz_mean (Matrix.mulVecLin (torusWindowMatrix B.N B.ε (B.len s) ⊤ * (torusWindowMatrix B.N B.ε (B.len B.last) ⊤)⁻¹)).toContinuousLinearMap
    hD (integrable_norm_pow_gaussian _)
  obtain ⟨_, _, -, hGc, -⟩ := exists_growth hG
  refine hd.eq_mean h hGc ((condExp_congr_ae ?_).trans (condExp_obs hε hε1 hg hr hch hs.2 hc.measurable (integrable_obs hε hε1 hg hr hch s hc.measurable hb))) k
  filter_upwards [hd.path] with ω hω
  rw [hω s hs]
  rfl

/-- The mean of `w̄(x) u_t(x)³` given `h_{K-1}`. -/
private theorem cubic_eq_mean {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) {t : ℝ} (ht : t ∈ Icc 0 B.last) (k : B.Fld) :
    B.back t B.last (fun k' => B.back 0 t (fun k'' => B.wbar F k'' x) k' * B.u t k' x ^ 3) k = ∫ v, B.wbar F (evalAt B 0 (L k + v)) x * B.u t (evalAt B t (L k + v)) x ^ 3 ∂P.map V := by
  have hl := last_nonneg (B := B) hε
  have hw := isTame_wbar hε hε1 hr hF x
  have hu3 : IsTame fun k : B.Fld => B.u t k x ^ 3 := by
    have h := isTame_u (B := B) t x
    refine (funext fun k => ?_ : (fun k : B.Fld => B.u t k x ^ 3) = _) ▸ (h.mul h).mul h
    ring
  have hΨ : IsTame fun q : C(unitInterval, TorusSite B.N → ℝ) => B.wbar F (evalAt B 0 q) x * B.u t (evalAt B t q) x ^ 3 := (hw.comp_clm (evalAt B 0)).mul (hu3.comp_clm (evalAt B t))
  obtain ⟨C, m, h⟩ := hΨ.polyLip
  obtain ⟨C', m', hw'⟩ := id hw
  have he : (fun ω => B.wbar F (evalAt B 0 (L (H (B.len B.last) ω) + V ω)) x * B.u t (evalAt B t (L (H (B.len B.last) ω) + V ω)) x ^ 3) =ᵐ[P]
      fun ω => B.wbar F (H (B.len 0) ω) x * B.u t (H (B.len t) ω) x ^ 3 := by
    filter_upwards [hd.path] with ω hω
    rw [hω 0 ⟨by norm_num, hl⟩, hω t ⟨by linarith [ht.1], ht.2⟩]
    rfl
  refine hd.eq_mean h (((hw.back 0 t).mul hu3).back t B.last).continuous ((condExp_congr_ae he).trans (condExp_two hε hε1 hg hr hch ht.1 ht.2 (a := fun k => B.wbar F k x) (b := fun k => B.u t k x ^ 3)
    hw.continuous.measurable hu3.continuous.measurable (integrable_obs hε hε1 hg hr hch 0 hw.continuous.measurable hw'.growth) ?_)) k
  exact (hd.integrable hΨ.continuous.measurable h.growth).congr he

/-- The integral over the levels and the mean are exchanged. -/
private theorem psi_eq_mean {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) (k : B.Fld) :
    -(1 / 3) * (∫ t in (0 : ℝ)..B.last, B.σ t * B.back t B.last (fun k' => B.back 0 t (fun k'' => B.wbar F k'' x) k' * B.u t k' x ^ 3) k) =
      ∫ v, B.wbar F (evalAt B 0 (L k + v)) x * B.psi (fun t => evalAt B t (L k + v)) x ∂P.map V := by
  have hν := hd.prob_noise
  have hl := last_nonneg (B := B) hε
  have hσ := continuous_sigma (B := B) hε hr
  obtain ⟨K, hK, hu⟩ := exists_u_bound hε hε1 hr 0 B.last x
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B.last)).exists_bound_of_continuousOn hσ.continuousOn
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 ⟨le_rfl, hl⟩)
  have hw := isTame_wbar hε hε1 hr hF x
  obtain ⟨C, m, hC⟩ := (hw.comp_clm (evalAt B 0))
  have hC0 := hC.nonneg
  let g : C(unitInterval, TorusSite B.N → ℝ) → ℝ → ℝ := fun v t => B.wbar F (evalAt B 0 (L k + v)) x * (B.σ t * B.u t (evalAt B t (L k + v)) x ^ 3)
  have hgc : Continuous (Function.uncurry g) := by
    have h1 : Continuous fun p : C(unitInterval, TorusSite B.N → ℝ) × ℝ => L k + p.1 := continuous_const.add continuous_fst
    exact (hC.diff.continuous.comp h1).mul ((hσ.comp continuous_snd).mul (((continuous_u hε hε1 hr x).comp (continuous_snd.prodMk (continuous_evalAt.comp (continuous_snd.prodMk h1)))).pow 3))
  let b : C(unitInterval, TorusSite B.N → ℝ) → ℝ := fun v => C * (S * K ^ 3) * ((1 + ‖L k‖) + ‖v‖) ^ (m + 3)
  have hb : Integrable b (P.map V) := (integrable_add_pow (fun v => norm_nonneg v) continuous_norm.aestronglyMeasurable hd.mom_noise (by positivity) _).const_mul _
  have hbd (v : C(unitInterval, TorusSite B.N → ℝ)) (t : ℝ) (ht : t ∈ Icc 0 B.last) : ‖g v t‖ ≤ b v := by
    have hn : ‖L k + v‖ ≤ (1 + ‖L k‖) + ‖v‖ := by linarith [norm_add_le (L k) v]
    have h1 : ‖B.wbar F (evalAt B 0 (L k + v)) x‖ ≤ C * ((1 + ‖L k‖) + ‖v‖) ^ m :=
      (hC.growth _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [norm_add_le (L k) v]) m) hC0)
    have h2 : |B.u t (evalAt B t (L k + v)) x| ≤ K * ((1 + ‖L k‖) + ‖v‖) := (hu t ht _).trans (mul_le_mul_of_nonneg_left (((L k + v).norm_coe_le_norm _).trans hn) hK)
    have h3 : ‖B.σ t * B.u t (evalAt B t (L k + v)) x ^ 3‖ ≤ S * (K * ((1 + ‖L k‖) + ‖v‖)) ^ 3 := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hS t ht) (pow_le_pow_left₀ (abs_nonneg _) h2 3) (by positivity) hS0
    refine (norm_mul_le _ _).trans ((mul_le_mul h1 h3 (norm_nonneg _) (by positivity)).trans_eq ?_)
    simp only [b]
    ring
  have hi : Integrable (Function.uncurry g) ((P.map V).prod (volume.restrict (Ioc 0 B.last))) := by
    refine (hb.comp_fst _).mono' hgc.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
    exact hbd p.1 p.2 (Ioc_subset_Icc_self hp)
  have h1 (v : C(unitInterval, TorusSite B.N → ℝ)) : B.wbar F (evalAt B 0 (L k + v)) x * B.psi (fun t => evalAt B t (L k + v)) x = -(1 / 3) * ∫ t in Ioc 0 B.last, g v t := by
    rw [LowerBlock.psi, ← intervalIntegral.integral_of_le hl]
    simp only [g]
    rw [intervalIntegral.integral_const_mul]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_integral_swap hi, intervalIntegral.integral_of_le hl]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [cubic_eq_mean hε hε1 hg hr hch hd hF x (Ioc_subset_Icc_self ht), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [g]
  ring

private theorem next_eq_smooth {F : B.Fld → ℝ} (hF : IsTrialFunction F) (k : B.Fld) :
    B.next F k = ∫ v, smooth B F (L k + v) ∂P.map V - ∑ x, B.back 0 B.last (fun k' => B.wbar F k' x * B.psiBar k' x) k := by
  have hl := last_nonneg (B := B) hε
  have hν := hd.prob_noise
  have hF' := isTame_of_isTrialFunction hF
  have hs {Ψ : C(unitInterval, TorusSite B.N → ℝ) → ℝ} (h : IsTame Ψ) : Integrable (fun v => Ψ (L k + v)) (P.map V) := by
    obtain ⟨C, m, h⟩ := h.polyLip
    exact integrable_shift h hd.mom_noise _
  have h2 (x : TorusSite B.N) : Integrable (fun v => B.wbar F (evalAt B 0 (L k + v)) x * B.psi (fun t => evalAt B t (L k + v)) x) (P.map V) :=
    hs (((isTame_wbar hε hε1 hr hF x).comp_clm (evalAt B 0)).mul (isTame_psi hε hε1 hr x))
  simp only [LowerBlock.next, smooth]
  rw [integral_add (hs (hF'.comp_clm (evalAt B (-1)))) (integrable_finsetSum _ fun x _ => h2 x), integral_finsetSum _ fun x _ => h2 x,
    ← back_eq_mean hε hε1 hg hr hch hd ⟨le_rfl, by linarith⟩ hF.polyLipschitz, Finset.sum_sub_distrib, add_sub_assoc]
  simp only [psi_eq_mean hε hε1 hg hr hch hd hF]

/-- **`F⁺` is the mean of `F + ∑ₓ w̄(x)(ψ(x) - ψ̄(x))` over the path**, for every value of `h_{K-1}` (e.lower.Fplus). -/
theorem next_eq_mean {F : B.Fld → ℝ} (hF : IsTrialFunction F) (k : B.Fld) : B.next F k = ∫ v, total B F (L k + v) ∂P.map V := by
  have hl := last_nonneg (B := B) hε
  have hν := hd.prob_noise
  obtain ⟨C, m, h1⟩ := (isTame_smooth hε hε1 hr hF).polyLip
  have h2 (x : TorusSite B.N) := polyLipschitz_term hε hε1 hr hF hg x
  have h3 (x : TorusSite B.N) : Integrable (fun v => B.wbar F (evalAt B 0 (L k + v)) x * B.psiBar (evalAt B 0 (L k + v)) x) (P.map V) := by
    obtain ⟨D, n, h⟩ := polyLip_comp (h2 x) (evalAt B 0)
    exact integrable_shift h hd.mom_noise _
  rw [next_eq_smooth hε hε1 hg hr hch hd hF]
  simp only [total_eq, rough]
  rw [integral_sub (integrable_shift h1 hd.mom_noise _) (integrable_finsetSum _ fun x _ => h3 x), integral_finsetSum _ fun x _ => h3 x]
  simp only [back_eq_mean hε hε1 hg hr hch hd ⟨by norm_num, hl⟩ (h2 _)]

/-- `F⁺` is in the class of functions that are differentiated twice. -/
theorem isTame_next {F : B.Fld → ℝ} (hF : IsTrialFunction F) : IsTame (B.next F) := by
  have hl : 0 < B.last := zero_lt_one.trans_le (one_le_last hε hε1)
  have hν := hd.prob_noise
  rw [show B.next F = _ from funext (next_eq_smooth hε hε1 hg hr hch hd hF)]
  refine ((isTame_smooth hε hε1 hr hF).mean hd.mom_noise L).sub (isTame_sum _ fun x _ => ?_)
  obtain ⟨C, m, -, hc, hb, -⟩ := exists_growth (polyLipschitz_term hε hε1 hr hF hg x)
  exact isTame_back hε hε1 hr hl hc.measurable hb

end

end Phi44Eps.Proofs.LowerIdentity
