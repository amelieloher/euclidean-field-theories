module

public import Phi44Eps.Statements.S16.Identity
public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S17.TestVectors.Jensen

/-!
# The exchange of `h_s` and `h_ρ`

Paper `paper/phi44eps.tex`, line 5994 (e.obs.backward), as it is used at lines 7236–7242. The pair `(h_s, h_ρ)` has two descriptions (`TestVector.lintegral_coarse`). So for `f = f(h_s)` and `g = g(h_ρ)` in `L²`, of any sign,
`E[f(h_s) E_{s,h_s}[g(h_ρ)]] = E[E[f(h_s) | h_ρ] g(h_ρ)]` (`swap`). For a gradient `V` this gives `E[⟨u(h_s), E[V | h_s]⟩] = E[⟨E[u(h_s) | h_ρ], E[V | h_ρ]⟩]` (`pairing_swap`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

open NoiseLayer ObsResponse

variable {M : ObsModel} {ρ s R : ℝ} {h : M.Fld}

private theorem measurable_coarseLaw : Measurable fun k => M.coarseLaw s ρ R h k := by
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  have h1 := TestVector.measurable_lintegral_coarse (M := M) (s := s) (ρ := ρ) (R := R) (h := h) (F := fun p => t.indicator 1 p.1) ((measurable_one.indicator ht).comp measurable_fst)
  refine (congrArg Measurable (funext fun k => ?_)).mpr h1
  exact (lintegral_indicator_one ht).symm

/-- The laws of `h_s` given `h_ρ` as a kernel. -/
private noncomputable def coarseKernel (M : ObsModel) (s ρ R : ℝ) (h : M.Fld) : Kernel M.Fld M.Fld := ⟨fun k => M.coarseLaw s ρ R h k, measurable_coarseLaw⟩

private theorem isMarkovKernel_coarseKernel : IsMarkovKernel (coarseKernel M s ρ R h) := ⟨fun k => TestVector.isProbabilityMeasure_coarseLaw k⟩

private theorem joint_eq (hM : M.IsAdmissible) (hρ : 0 < ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) :
    M.obsLaw s (.ofReal R) h ⊗ₘ obsKernel M ρ s = (M.obsLaw ρ (.ofReal R) h ⊗ₘ coarseKernel M s ρ R h).map Prod.swap := by
  have hs := hρ.trans_le hρs
  have hP := isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  have hP' := isProbabilityMeasure_obsLaw hM ρ (.ofReal R) h
  have hK := isMarkovKernel_obsKernel hM ρ hs
  have hC := isMarkovKernel_coarseKernel (M := M) (s := s) (ρ := ρ) (R := R) (h := h)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [Measure.lintegral_compProd hF, lintegral_map hF measurable_swap, Measure.lintegral_compProd (f := fun p => F p.swap) (hF.comp measurable_swap)]
  simp only [obsKernel_apply hM ρ hs]
  exact TestVector.lintegral_coarse hM hρ hρs hsR hρR hF

/-- **The exchange of `h_s` and `h_ρ`** for functions of any sign. -/
theorem swap (hM : M.IsAdmissible) (hρ : 0 < ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) {f g : M.Fld → ℝ} (hf : MemLp f 2 (M.obsLaw s (.ofReal R) h)) (hg : MemLp g 2 (M.obsLaw ρ (.ofReal R) h)) :
    Integrable (fun k' => f k' * ∫ q, g q ∂M.obsLaw ρ (.ofReal s) k') (M.obsLaw s (.ofReal R) h) ∧
      Integrable (fun k => (∫ k', f k' ∂M.coarseLaw s ρ R h k) * g k) (M.obsLaw ρ (.ofReal R) h) ∧
      ∫ k', f k' * ∫ q, g q ∂M.obsLaw ρ (.ofReal s) k' ∂M.obsLaw s (.ofReal R) h = ∫ k, (∫ k', f k' ∂M.coarseLaw s ρ R h k) * g k ∂M.obsLaw ρ (.ofReal R) h := by
  have hs := hρ.trans_le hρs
  have hP := isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  have hP' := isProbabilityMeasure_obsLaw hM ρ (.ofReal R) h
  have hK := isMarkovKernel_obsKernel hM ρ hs
  have hC := isMarkovKernel_coarseKernel (M := M) (s := s) (ρ := ρ) (R := R) (h := h)
  have hb : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 (hρ.trans hρR), fun e => absurd e ENNReal.ofReal_ne_top⟩
  have hg' : MemLp g 2 (obsKernel M ρ s ∘ₘ M.obsLaw s (.ofReal R) h) := by rwa [← obsLaw_eq_comp hM hb hρ hρs (ENNReal.ofReal_le_ofReal hsR)]
  have hi : Integrable (fun p : M.Fld × M.Fld => f p.1 * g p.2) (M.obsLaw s (.ofReal R) h ⊗ₘ obsKernel M ρ s) := (TwoScale.memLp_fst hf).integrable_mul (TwoScale.memLp_snd hg')
  have hj := joint_eq (h := h) hM hρ hρs hsR hρR
  have hi' : Integrable (fun p : M.Fld × M.Fld => f p.2 * g p.1) (M.obsLaw ρ (.ofReal R) h ⊗ₘ coarseKernel M s ρ R h) := by
    rw [hj] at hi
    exact hi.comp_measurable measurable_swap
  obtain ⟨-, a1, a2⟩ := TwoScale.tower hi
  obtain ⟨-, b1, b2⟩ := TwoScale.tower hi'
  simp only [obsKernel_apply hM ρ hs, integral_const_mul] at a1 a2
  simp only [integral_mul_const] at b1 b2
  refine ⟨a1, b1, a2.trans (Eq.trans ?_ b2.symm)⟩
  rw [hj, integral_map measurable_swap.aemeasurable (hj ▸ hi.aestronglyMeasurable)]
  rfl

/-! ### Conditional means -/

section Mean

variable {R : ℝ≥0∞}

/-- The conditional mean of an `L²` function of `η` is in `L²`. -/
theorem memLp_condMean (hM : M.IsAdmissible) (hb : IsChainBase R h) (hs : M.s₀ ≤ s) (hsR : .ofReal s ≤ R) {f : M.Fld → ℝ} (hf : MemLp f 2 (M.etaLaw R h)) :
    MemLp (fun k => ∫ η, f η ∂M.etaLaw (.ofReal s) k) 2 (M.obsLaw s R h) := by
  obtain ⟨κ, hκ, e, H⟩ := exists_etaKernel hM hs
  have hP := isProbabilityMeasure_obsLaw hM s R h
  rw [H R h hb hsR] at hf
  simpa only [e] using memLp_mean hf

/-- `E[E[f | h_s]] = E[f]`, with the integrability of `f` under almost every conditional law. -/
theorem integral_condMean (hM : M.IsAdmissible) (hb : IsChainBase R h) (hs : M.s₀ ≤ s) (hsR : .ofReal s ≤ R) {f : M.Fld → ℝ} (hf : MemLp f 2 (M.etaLaw R h)) :
    (∀ᵐ k ∂M.obsLaw s R h, MemLp f 2 (M.etaLaw (.ofReal s) k)) ∧ ∫ k, ∫ η, f η ∂M.etaLaw (.ofReal s) k ∂M.obsLaw s R h = ∫ η, f η ∂M.etaLaw R h := by
  obtain ⟨κ, hκ, e, H⟩ := exists_etaKernel hM hs
  have hP := isProbabilityMeasure_obsLaw hM s R h
  have hE : IsProbabilityMeasure (M.etaLaw R h) := isProbabilityMeasure_obsLaw hM _ R h
  have hi := hf.integrable one_le_two
  have hmix := H R h hb hsR
  rw [hmix] at hf hi ⊢
  refine ⟨?_, ?_⟩
  · simpa only [e] using ae_memLp hf
  · simpa only [e] using integral_mean hi

end Mean

/-- `E[f | h_s] = E[E[f | h_ρ] | h_s]`. -/
theorem condMean_tower (hM : M.IsAdmissible) (hρ : M.s₀ ≤ ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) {f : M.Fld → ℝ} (hf : MemLp f 2 (M.etaLaw (.ofReal R) h)) :
    ∀ᵐ k ∂M.obsLaw s (.ofReal R) h, ∫ η, f η ∂M.etaLaw (.ofReal s) k = ∫ q, ∫ η, f η ∂M.etaLaw (.ofReal ρ) q ∂M.obsLaw ρ (.ofReal s) k := by
  have h0 := hM.s₀_pos
  have hs : 0 < s := by linarith
  have hb (R : ℝ) (hR : 0 < R) (h : M.Fld) : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 hR, fun e => absurd e ENNReal.ofReal_ne_top⟩
  filter_upwards [(integral_condMean hM (hb R (by linarith) h) (hρ.trans hρs) (ENNReal.ofReal_le_ofReal hsR) hf).1] with k hk
  exact (integral_condMean hM (hb s hs k) hρ (ENNReal.ofReal_le_ofReal hρs) hk).2.symm

/-- **The pairing of a function of `h_s` with a conditional gradient, seen from the length `ρ`** (lines 7236–7242). -/
theorem pairing_swap (hM : M.IsAdmissible) (hρ : M.s₀ ≤ ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) {u V : M.Fld → M.Fld} (hu : ∀ x, MemLp (fun k => u k x) 2 (M.obsLaw s (.ofReal R) h))
    (hV : ∀ x, MemLp (fun η => V η x) 2 (M.etaLaw (.ofReal R) h)) :
    ∫ k, u k ⬝ᵥ M.condGrad s V k ∂M.obsLaw s (.ofReal R) h = ∫ k, (fun x => ∫ k', u k' x ∂M.coarseLaw s ρ R h k) ⬝ᵥ M.condGrad ρ V k ∂M.obsLaw ρ (.ofReal R) h := by
  have h0 := hM.s₀_pos
  have hb : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 (by linarith), fun e => absurd e ENNReal.ofReal_ne_top⟩
  have h1 (x : TorusSite M.N) := swap (h := h) hM (h0.trans_le hρ) hρs hsR hρR (hu x) (memLp_condMean hM hb hρ (ENNReal.ofReal_le_ofReal hρR.le) (hV x))
  have h2 (x : TorusSite M.N) : (fun k => u k x * M.condGrad s V k x) =ᵐ[M.obsLaw s (.ofReal R) h] fun k => u k x * ∫ q, M.condGrad ρ V q x ∂M.obsLaw ρ (.ofReal s) k := by
    filter_upwards [condMean_tower hM hρ hρs hsR (hV x)] with k hk
    exact congrArg _ hk
  simp only [dotProduct]
  rw [integral_finsetSum _ fun x _ => ((h1 x).1.congr (h2 x).symm)]
  exact (Finset.sum_congr rfl fun x _ => (integral_congr_ae (h2 x)).trans (h1 x).2.2).trans (integral_finsetSum _ fun x _ => (h1 x).2.1).symm

/-- The mean over the pair `(h_ρ, η)` of `⟨v(h_ρ), V(η)⟩`. -/
theorem towerMean_pairing (hM : M.IsAdmissible) (hρ : M.s₀ ≤ ρ) (hρR : ρ ≤ R) {V : M.Fld → M.Fld} (hV : ∀ x, MemLp (fun η => V η x) 2 (M.etaLaw (.ofReal R) h)) (v : M.Fld → M.Fld) :
    M.towerMean ρ (.ofReal R) h (fun k η => v k ⬝ᵥ V η) = ∫ k, v k ⬝ᵥ M.condGrad ρ V k ∂M.obsLaw ρ (.ofReal R) h := by
  have h0 := hM.s₀_pos
  have hb : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 (by linarith), fun e => absurd e ENNReal.ofReal_ne_top⟩
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun x => (integral_condMean hM hb hρ (ENNReal.ofReal_le_ofReal hρR) (hV x)).1] with k hk
  have hE : IsProbabilityMeasure (M.etaLaw (.ofReal ρ) k) := isProbabilityMeasure_obsLaw hM _ _ k
  simp only [dotProduct]
  rw [integral_finsetSum _ fun x _ => ((hk x).integrable one_le_two).const_mul _]
  exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _

end Phi44Eps.Proofs.Sharp
