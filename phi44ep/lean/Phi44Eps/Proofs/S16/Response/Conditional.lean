module

public import Phi44Eps.Statements.S16.Identity
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.FormDomain.Multiplier
import Phi44Eps.Proofs.S9.ChainExists.PairLaw
import Phi44Eps.Proofs.S16.Coupling.Main
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Order.Monotone
import Phi44Eps.Proofs.S16.Response.Tower

/-!
# Conditional covariances of increasing functions

Paper `paper/phi44eps.tex`, Lemma 16.3(ii), line 6204, proof line 6218. The target is `obsOrderConditional`. The covariance of `F` and `F'` is the mean of the conditional covariances plus the covariance of the
conditional means. Both terms are nonnegative by association. The conditional means of a bounded increasing function are increasing in `h_s` by the ordered coupling of Lemma 16.2(iii); for `F ∈ L²` one truncates.
If `s = R` the law of `h_s` is a unit mass and the second term is zero.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ObsResponse

/-! ### Truncation -/

private noncomputable def trunc (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min n x)

private theorem trunc_mono (n : ℕ) : Monotone (trunc n) := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private theorem abs_trunc_le (n : ℕ) (x : ℝ) : |trunc n x| ≤ n :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

private theorem abs_trunc_le_abs (n : ℕ) (x : ℝ) : |trunc n x| ≤ |x| := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine abs_le.2 ⟨?_, max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))⟩
  refine le_max_of_le_right (le_min (by linarith [abs_nonneg x]) (neg_abs_le x))

private theorem norm_trunc_le (n : ℕ) (x : ℝ) : ‖trunc n x‖ ≤ ‖x‖ := abs_trunc_le_abs n x

private theorem continuous_trunc (n : ℕ) : Continuous (trunc n) := by
  unfold trunc
  fun_prop

private theorem tendsto_trunc (x : ℝ) : Tendsto (fun n => trunc n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
  have h1 : |x| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  rw [trunc, min_eq_right ((le_abs_self x).trans h1), max_eq_right (by linarith [neg_abs_le x])]

/-! ### Limits of covariances -/

/-- Covariances converge under domination in `L²`. -/
private theorem tendsto_covariance {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {a a' : ℕ → E → ℝ} {b b' A A' : E → ℝ} (hm : ∀ n, AEStronglyMeasurable (a n) μ)
    (hm' : ∀ n, AEStronglyMeasurable (a' n) μ) (hb : MemLp b 2 μ) (hb' : MemLp b' 2 μ) (hA : MemLp A 2 μ) (hA' : MemLp A' 2 μ) (hle : ∀ n, ∀ᵐ k ∂μ, |a n k| ≤ A k)
    (hle' : ∀ n, ∀ᵐ k ∂μ, |a' n k| ≤ A' k) (hl : ∀ᵐ k ∂μ, Tendsto (fun n => a n k) atTop (𝓝 (b k))) (hl' : ∀ᵐ k ∂μ, Tendsto (fun n => a' n k) atTop (𝓝 (b' k))) :
    Tendsto (fun n => cov[a n, a' n; μ]) atTop (𝓝 (cov[b, b'; μ])) := by
  have h1 (n : ℕ) : MemLp (a n) 2 μ := hA.mono' (hm n) (hle n)
  have h1' (n : ℕ) : MemLp (a' n) 2 μ := hA'.mono' (hm' n) (hle' n)
  have e (n : ℕ) : cov[a n, a' n; μ] = ∫ k, a n k * a' n k ∂μ - (∫ k, a n k ∂μ) * ∫ k, a' n k ∂μ := covariance_eq_sub (h1 n) (h1' n)
  have e' : cov[b, b'; μ] = ∫ k, b k * b' k ∂μ - (∫ k, b k ∂μ) * ∫ k, b' k ∂μ := covariance_eq_sub hb hb'
  simp only [e, e']
  refine Tendsto.sub ?_ (Tendsto.mul ?_ ?_)
  · refine tendsto_integral_of_dominated_convergence (fun k => A k * A' k) (fun n => (hm n).mul (hm' n)) (hA.integrable_mul hA') (fun n => ?_) ?_
    · filter_upwards [hle n, hle' n] with k h2 h3
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)
    · filter_upwards [hl, hl'] with k h2 h3 using h2.mul h3
  · exact tendsto_integral_of_dominated_convergence A hm (hA.integrable one_le_two) hle hl
  · exact tendsto_integral_of_dominated_convergence A' hm' (hA'.integrable one_le_two) hle' hl'

/-- The covariance of two conditional means is nonnegative if it is so for the truncated functions. -/
private theorem covariance_mean_nonneg {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {κ : Kernel E F} [IsProbabilityMeasure μ] [IsMarkovKernel κ] {f f' : F → ℝ}
    (hf : MemLp f 2 (κ ∘ₘ μ)) (hf' : MemLp f' 2 (κ ∘ₘ μ)) (H : ∀ n : ℕ, 0 ≤ cov[fun k => ∫ y, trunc n (f y) ∂κ k, fun k => ∫ y, trunc n (f' y) ∂κ k; μ]) :
    0 ≤ cov[fun k => ∫ y, f y ∂κ k, fun k => ∫ y, f' y ∂κ k; μ] := by
  have hT {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) (n : ℕ) : MemLp (fun y => trunc n (f y)) 2 (κ ∘ₘ μ) :=
    hf.mono ((continuous_trunc n).comp_aestronglyMeasurable hf.aestronglyMeasurable) (.of_forall fun y => norm_trunc_le n (f y))
  have hle {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) (n : ℕ) : ∀ᵐ k ∂μ, |∫ y, trunc n (f y) ∂κ k| ≤ ∫ y, ‖f y‖ ∂κ k := by
    filter_upwards [ae_memLp hf] with k hk
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hk.integrable one_le_two).norm (.of_forall fun y => norm_trunc_le n (f y))
  have hl {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) : ∀ᵐ k ∂μ, Tendsto (fun n => ∫ y, trunc n (f y) ∂κ k) atTop (𝓝 (∫ y, f y ∂κ k)) := by
    filter_upwards [ae_memLp hf] with k hk
    exact tendsto_integral_of_dominated_convergence (fun y => ‖f y‖) (fun n => (continuous_trunc n).comp_aestronglyMeasurable hk.aestronglyMeasurable) (hk.integrable one_le_two).norm
      (fun n => .of_forall fun y => norm_trunc_le n (f y)) (.of_forall fun y => tendsto_trunc (f y))
  exact ge_of_tendsto' (tendsto_covariance (fun n => (memLp_mean (hT hf n)).aestronglyMeasurable) (fun n => (memLp_mean (hT hf' n)).aestronglyMeasurable) (memLp_mean hf) (memLp_mean hf')
    (memLp_mean hf.norm) (memLp_mean hf'.norm) (hle hf) (hle hf') (hl hf) (hl hf')) H

/-! ### The laws of `η` -/

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

theorem isBase_ofReal (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) (k : M.Fld) : M.IsBase (.ofReal s) k := by
  have h0 := hM.s₀_pos.trans hs
  exact ⟨⟨ENNReal.ofReal_pos.2 h0, fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff h0).2 hs⟩

/-- All laws of `η` have the same null sets. -/
theorem etaLaw_ac (hM : M.IsAdmissible) {R' : ℝ≥0∞} {h' : M.Fld} (hb : M.IsBase R h) (hb' : M.IsBase R' h') : M.etaLaw R h ≪ M.etaLaw R' h' := by
  obtain ⟨U, -, e⟩ := ObsForm.exists_etaLaw_eq_gibbsMeasure hM hb
  obtain ⟨U', hU', e'⟩ := ObsForm.exists_etaLaw_eq_gibbsMeasure hM hb'
  rw [e, e']
  exact (FormDomain.gibbsMeasure_ac U).trans (FormDomain.ac_gibbsMeasure hU'.continuous)

/-- The mean of a bounded increasing function is increasing in the observation (line 6218). -/
theorem mean_mono (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) {G : M.Fld → ℝ} (hG : Monotone G) {C : ℝ} (hC : ∀ η, |G η| ≤ C)
    (hm : ∀ k, AEStronglyMeasurable G (M.etaLaw (.ofReal s) k)) : Monotone fun k => ∫ η, G η ∂M.etaLaw (.ofReal s) k := by
  intro k k' hk
  have hb := isBase_ofReal hM hs
  obtain ⟨Ω, _, P, φ, φ', H, H', hch, hch', -, -, ho⟩ := obsNaturalSizeCoupling M hM (.ofReal s) k k' (hb k) (hb k')
  have hP := hch.isProbabilityMeasure
  have hmem : M.s₀ ∈ chainLengths (ENNReal.ofReal s) := ⟨hM.s₀_pos, ENNReal.ofReal_le_ofReal hs.le⟩
  have hlaw {k : M.Fld} {φ : Ω → M.Fld} {H : ℝ → Ω → M.Fld} (hch : IsTorusChain M.N M.ε M.g M.lam (.ofReal s) k φ H P) : P.map (H M.s₀) = M.etaLaw (.ofReal s) k := by
    have h1 := congrArg (Measure.map Prod.snd) (observationPairLaw M.N M.ε M.g M.lam (.ofReal s) k hM.ε_nonneg hM.ε_le hM.param (hb k).chain Ω P φ H hch M.s₀ hmem)
    rwa [Measure.map_map measurable_snd (hch.measurable_field.prodMk (hch.measurable_obs _ hmem))] at h1
  have hHm := hch.measurable_obs _ hmem
  have hHm' := hch'.measurable_obs _ hmem
  have m1 := hm k
  have m2 := hm k'
  rw [← hlaw hch] at m1
  rw [← hlaw hch'] at m2
  change ∫ η, G η ∂M.etaLaw (.ofReal s) k ≤ ∫ η, G η ∂M.etaLaw (.ofReal s) k'
  rw [← hlaw hch, ← hlaw hch', integral_map hHm.aemeasurable m1, integral_map hHm'.aemeasurable m2]
  refine integral_mono_ae (Integrable.of_bound (m1.comp_measurable hHm) C (.of_forall fun ω => hC _)) (Integrable.of_bound (m2.comp_measurable hHm') C (.of_forall fun ω => hC _)) ?_
  filter_upwards [ho hk] with ω hω using hG (hω.2 _ hmem)

end ObsResponse

open ObsResponse ObsForm

/-- **Lemma 16.3(ii), Order and freezing: conditional covariances** (`Phi44Eps.ObsOrder.partConditional.Stmt`, line 6204). -/
theorem obsOrderConditional : Phi44Eps.ObsOrder.partConditional.Stmt := by
  intro M hM R h hR s hs hsR F F' hF hF' hFm hFm'
  have hb := hR.base
  have hbs := isBase_ofReal hM hs
  obtain ⟨κ, hκ, hκe, hmix⟩ := exists_etaKernel hM hs.le
  have hmix := hmix R h hb.chain hsR
  have hPo : IsProbabilityMeasure (M.obsLaw s R h) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 s R h
  have hL : MemLp F 2 (κ ∘ₘ M.obsLaw s R h) := hmix ▸ hF
  have hL' : MemLp F' 2 (κ ∘ₘ M.obsLaw s R h) := hmix ▸ hF'
  -- "increasing" is a property for all laws of `η` at once
  have hac (k : M.Fld) : M.etaLaw (.ofReal s) k ≪ M.etaLaw R h := etaLaw_ac hM (hbs k) hb
  obtain ⟨h1, h2⟩ := total_covariance hL hL'
  rw [← hmix] at h2
  simp only [hκe] at h1 h2
  have h3 : 0 ≤ ∫ k, cov[F, F'; M.etaLaw (.ofReal s) k] ∂M.obsLaw s R h := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_memLp hL, ae_memLp hL'] with k hk hk'
    rw [hκe] at hk hk'
    obtain ⟨G, hG, e⟩ := hFm
    obtain ⟨G', hG', e'⟩ := hFm'
    exact obsAssociation M hM _ k (hbs k) M.s₀ le_rfl (hbs k).lt F F' hk hk' ⟨G, hG, (hac k).ae_eq e⟩ ⟨G', hG', (hac k).ae_eq e'⟩
  have h4 : 0 ≤ cov[fun k => ∫ η, F η ∂κ k, fun k => ∫ η, F' η ∂κ k; M.obsLaw s R h] := by
    rcases hsR.lt_or_eq with hlt | heq
    · -- the truncated functions
      have key {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw R h)) (hFm : AEMonotone (M.etaLaw R h) F) (n : ℕ) :
          MemLp (fun k => ∫ η, trunc n (F η) ∂κ k) 2 (M.obsLaw s R h) ∧ Monotone fun k => ∫ η, trunc n (F η) ∂κ k := by
        obtain ⟨G, hG, e⟩ := hFm
        have hm : AEStronglyMeasurable (fun η => trunc n (F η)) (M.etaLaw R h) := (continuous_trunc n).comp_aestronglyMeasurable hF.aestronglyMeasurable
        have e1 : (fun η => trunc n (F η)) =ᵐ[M.etaLaw R h] fun η => trunc n (G η) := e.mono fun η hη => by simp only [hη]
        refine ⟨memLp_mean (hmix ▸ hF.mono hm (.of_forall fun η => norm_trunc_le n (F η))), ?_⟩
        have e2 : (fun k => ∫ η, trunc n (F η) ∂κ k) = fun k => ∫ η, trunc n (G η) ∂M.etaLaw (.ofReal s) k := funext fun k => by
          rw [hκe]
          exact integral_congr_ae ((hac k).ae_eq e1)
        rw [e2]
        exact mean_mono hM hs (fun _ _ hη => trunc_mono n (hG hη)) (fun η => abs_trunc_le n (G η)) fun k => (hm.congr e1).mono_ac (hac k)
      refine covariance_mean_nonneg hL hL' fun n => ?_
      obtain ⟨a1, a2⟩ := key hF hFm n
      obtain ⟨b1, b2⟩ := key hF' hFm' n
      exact obsAssociation M hM R h hb s hs.le hlt _ _ a1 b1 ⟨_, a2, EventuallyEq.rfl⟩ ⟨_, b2, EventuallyEq.rfl⟩
    · have e : M.obsLaw s R h = Measure.dirac h := by
        rw [← heq]
        exact ObsLaws.obsLaw_self hM.param.1 (hM.s₀_pos.trans hs) h
      rw [e, covariance]
      simp only [integral_dirac, sub_self, mul_zero, le_refl]
  simp only [hκe] at h4
  exact ⟨h1, h3, by linarith⟩

end Phi44Eps.Proofs
