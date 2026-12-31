module

public import Phi44Eps.Statements.S15.ResponseStatements
import Phi44Eps.Proofs.S15.Correlation.Main
import Phi44Eps.Proofs.S15.CorrelationLimit.Kernel
import Phi44Eps.Proofs.S15.CorrelationLimit.Main
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.S15.Spectrum.Critical
import Phi44Eps.Proofs.S15.Spectrum.Mobility
import Phi44Eps.Proofs.S15.Spectrum.Torus
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The spectrum of the response, and the limits of the responses on tori

The targets are `responseSpectrum` (`paper/phi44eps.tex`, lines 5740–5788) and `responseLimits` (line 5809).

For the limits let `Γ_n` be the kernel on the torus and `Γ̄` that of the critical dynamics. By Lemma 15.7 `∑_{x ∈ 𝕋_n} |Γ_n(x) - Γ̄(x)| → 0`. So `Γ_κ[v₀] = ∑ Γ_n(x)` converges to `∑ Γ̄(x)`, and `Γ_n(x)` converges to
`Γ̄(x)` at every site. The kernels are at most `1/κ`, so for `v ∈ ℓ¹` dominated convergence of the double series gives the limit of `Γ_κ[v]`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

open SpectrumKernel

/-- **The spectral measure of `X_v`** (`Phi44Eps.ResponseSpectrum.Stmt`; paper, lines 5740–5788). -/
theorem responseSpectrum : Phi44Eps.ResponseSpectrum.Stmt := fun _ hε _ hg hg' =>
  ⟨fun _ _ _ _ _ _ _ _ _ h v => (exists_torusSpectrum hε hg hg' h v).imp fun _ h => h.1, fun _ _ _ _ _ _ h _ hv => exists_criticalSpectrum hε hg hg' h hv⟩

namespace SpectrumKernel

section Torus

variable {n : ℕ} [NeZero n] {κ : ℝ} {Γ : TorusSite n → TorusSite n → ℝ}

/-- `Γ_κ[v₀] = ∑ₓ Γ_κ(x)` on a torus (e.vol.length, line 5806). -/
private theorem form_zeroWave (h : IsNonnegativeResponse κ Γ) : ∑ x, ∑ y, zeroWave n x * Γ x y * zeroWave n y = ∑ y, Γ 0 y := by
  have hn : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have := NeZero.pos n
    positivity
  have hw (x : TorusSite n) : zeroWave n x * zeroWave n 0 = ((n : ℝ) ^ 3)⁻¹ := by
    simp only [zeroWave]
    rw [← Real.rpow_add hn, ← Real.rpow_neg_one]
    norm_num
  have hrow (x : TorusSite n) : ∑ y, zeroWave n x * Γ x y * zeroWave n y = ((n : ℝ) ^ 3)⁻¹ * ∑ y, Γ 0 y := by
    rw [← Equiv.sum_comp (Equiv.subRight x) (Γ 0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : Γ 0 (Equiv.subRight x y) = Γ x y := (h.eq_row x y).symm
    rw [← hw x, h1, show zeroWave n y = zeroWave n 0 from rfl]
    ring
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 3 := by
    simp only [TorusSite, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  rw [hc, mul_inv_cancel_left₀ hn.ne']

/-- `Γ_κ[v]` for the periodisation of `v`, as a double series over `ℤ³`. -/
private theorem form_periodize {v : Field} (hv : Summable fun x => |v x|) :
    ∑ x, ∑ y, periodize n v x * Γ x y * periodize n v y = ∑' x, v x * ∑' y, v y * Γ (torusProj n x) (torusProj n y) := by
  have h1 (x : TorusSite n) : ∑ y, periodize n v x * Γ x y * periodize n v y = periodize n v x * fieldPairing (periodize n v) (Γ x) := by
    rw [fieldPairing, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [h1]
  have h2 := LocalLimits.fieldPairing_periodize n hv fun x => fieldPairing (periodize n v) (Γ x)
  rw [fieldPairing, tsum_fintype] at h2
  rw [h2, fieldPairing]
  refine tsum_congr fun x => ?_
  rw [LocalLimits.fieldPairing_periodize n hv, fieldPairing]

end Torus

variable {κ : ℝ} {Γ : Site → Site → ℝ} {Γs : ∀ q : ℝ × ℕ+, TorusSite q.2 → TorusSite q.2 → ℝ} {l : Filter (ℝ × ℕ+)}

private theorem entry_le {X : Type*} [AddCommGroup X] {G : X → X → ℝ} (h : IsNonnegativeResponse κ G) (x y : X) : |G x y| ≤ 1 / κ := by
  rw [abs_of_nonneg (h.nonneg x y), h.eq_row x y]
  exact (h.summable.le_tsum _ fun z _ => h.nonneg 0 z).trans h.sum_le

/-- The sums of the rows converge. -/
private theorem tendsto_row_sum (h : IsNonnegativeResponse κ Γ) (hl : Tendsto Prod.snd l atTop)
    (hgap : Tendsto (fun q => ∑ x, |Γs q 0 x - Γ 0 (torusRep x)|) l (𝓝 0)) : Tendsto (fun q => ∑ x, Γs q 0 x) l (𝓝 (∑' x, Γ 0 x)) := by
  have h1 : Tendsto (fun q : ℝ × ℕ+ => ∑ x : TorusSite q.2, Γ 0 (torusRep x)) l (𝓝 (∑' x, Γ 0 x)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun q => lt_of_le_of_lt ?_ ha⟩
    · obtain ⟨S, hS⟩ := (h.summable.hasSum.eventually_const_lt ha).exists
      filter_upwards [hl.eventually (CorrelationLimit.eventually_cube S)] with q hq
      have h2 := CorrelationLimit.sum_rep_mem hq fun x => Γ 0 (torusRep x)
      have h3 : ∑ y ∈ S, Γ 0 (torusRep (torusProj q.2 y)) = ∑ y ∈ S, Γ 0 y := Finset.sum_congr rfl fun y hy => congrArg (Γ 0) (hq y hy)
      rw [h3] at h2
      refine hS.trans_le (h2.symm.trans_le ?_)
      exact Finset.sum_le_univ_sum_of_nonneg fun x => h.nonneg 0 (torusRep x)
    · have h2 := h.summable.sum_le_tsum (Finset.univ.map ⟨torusRep, FiniteSet.torusRep_injective (N := (q.2 : ℕ))⟩) fun z _ => h.nonneg 0 z
      rwa [Finset.sum_map] at h2
  have h2 : Tendsto (fun q : ℝ × ℕ+ => ∑ x, Γs q 0 x - ∑ x : TorusSite q.2, Γ 0 (torusRep x)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun q => ?_) hgap
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  simpa only [sub_add_cancel, zero_add] using h2.add h1

/-- The kernels converge at every pair of sites. -/
private theorem tendsto_entry (h : IsNonnegativeResponse κ Γ) (hs : ∀ q, IsNonnegativeResponse κ (Γs q)) (hl : Tendsto Prod.snd l atTop)
    (hgap : Tendsto (fun q => ∑ x, |Γs q 0 x - Γ 0 (torusRep x)|) l (𝓝 0)) (x y : Site) : Tendsto (fun q => Γs q (torusProj q.2 x) (torusProj q.2 y)) l (𝓝 (Γ x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun q => norm_nonneg _) ?_ hgap
  filter_upwards [hl.eventually (CorrelationLimit.eventually_cube {y - x})] with q hq
  have h1 : torusRep (torusProj q.2 (y - x)) = y - x := hq _ (Finset.mem_singleton_self _)
  have h2 := Finset.single_le_sum (f := fun z => |Γs q 0 z - Γ 0 (torusRep z)|) (fun z _ => abs_nonneg _) (Finset.mem_univ (torusProj q.2 (y - x)))
  rwa [h1, FiniteSet.torusProj_sub, ← h.eq_row, ← (hs q).eq_row] at h2

/-- Dominated convergence for the double series. -/
private theorem tendsto_form (h : IsNonnegativeResponse κ Γ) (hs : ∀ q, IsNonnegativeResponse κ (Γs q)) (hl : Tendsto Prod.snd l atTop)
    (hgap : Tendsto (fun q => ∑ x, |Γs q 0 x - Γ 0 (torusRep x)|) l (𝓝 0)) {v : Field} (hv : Summable fun x => |v x|) :
    Tendsto (fun q => ∑' x, v x * ∑' y, v y * Γs q (torusProj q.2 x) (torusProj q.2 y)) l (𝓝 (∑' x, v x * ∑' y, v y * Γ x y)) := by
  have hb (q : ℝ × ℕ+) (x y : Site) : ‖v y * Γs q (torusProj q.2 x) (torusProj q.2 y)‖ ≤ |v y| * (1 / κ) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (entry_le (hs q) _ _) (abs_nonneg _)
  have h1 (x : Site) : Tendsto (fun q => ∑' y, v y * Γs q (torusProj q.2 x) (torusProj q.2 y)) l (𝓝 (∑' y, v y * Γ x y)) :=
    tendsto_tsum_of_dominated_convergence (hv.mul_right (1 / κ)) (fun y => (tendsto_entry h hs hl hgap x y).const_mul (v y)) (.of_forall fun q y => hb q x y)
  refine tendsto_tsum_of_dominated_convergence (hv.mul_right (∑' y, |v y| * (1 / κ))) (fun x => (h1 x).const_mul (v x)) (.of_forall fun q x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (hv.mul_right (1 / κ)).hasSum (hb q x)) (abs_nonneg _)

end SpectrumKernel

/-- **The responses on tori converge** (`Phi44Eps.ResponseLimits.Stmt`; paper, line 5809). -/
theorem responseLimits : Phi44Eps.ResponseLimits.Stmt := by
  intro ε hε g hg hg' Ω _ P _ W φ hφ κ hκ
  have h := (responseKernelCritical ε hε g hg hg' Ω P W φ hφ κ hκ).2
  choose Ωt mΩt Pt Wt φt hPt hφt using fun q : ℝ × ℕ+ => exists_torusDynamics hε hg hg' q.1 q.2
  have hs (q : ℝ × ℕ+) := (responseKernelTorus ε hε g hg hg' q.1 q.2 (Ωt q) (Pt q) (Wt q) (φt q) (hφt q) κ hκ).2
  have hl : Tendsto Prod.snd (criticalLimit ε g) atTop := tendsto_snd.mono_left curry_le_prod
  have hgap : Tendsto (fun q => ∑ x, |responseKernel (φt q) (Pt q) κ 0 x - responseKernel φ P κ 0 (torusRep x)|) (criticalLimit ε g) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun q => ha.trans_le (Finset.sum_nonneg fun x _ => abs_nonneg _), fun a ha => ?_⟩
    have h1 := responseKernelLimit ε hε g hg hg' Ω P W φ hφ κ hκ (a / 2) (half_pos ha)
    exact Eventually.mono h1 fun q hq => (hq (Ωt q) (Pt q) (Wt q) (φt q) (hφt q)).trans_lt (half_lt_self ha)
  have hform (q : ℝ × ℕ+) (w : TorusField q.2) : torusSpinResponse ε g q.1 q.2 κ w = ∑ x, ∑ y, w x * responseKernel (φt q) (Pt q) κ x y * w y := by
    obtain ⟨σ, -, -, h1⟩ := exists_torusSpectrum hε hg hg' (hφt q) w
    rw [← h1 κ hκ, responseForm_eq_sum]
  have hzero : Tendsto (fun q : ℝ × ℕ+ => torusSpinResponse ε g q.1 q.2 κ (zeroWave q.2)) (criticalLimit ε g) (𝓝 (∑' x, responseKernel φ P κ 0 x)) :=
    (tendsto_row_sum h hl hgap).congr fun q => by rw [hform, form_zeroWave (hs q)]
  obtain ⟨-, h2, h3⟩ := mobilityOfResponse ε hε g hg hg' Ω P W φ hφ κ hκ
  have hα : alphaExp ε ≠ 0 := by
    have := hε.1
    unfold alphaExp
    positivity
  have hL0 : 0 ≤ relaxLength ε φ P κ := by
    rw [relaxLength, invMobility, h2]
    exact Real.rpow_nonneg (mul_nonneg hκ.le (inv_nonneg.2 (mul_pos hκ h.sum_pos).le)) _
  refine ⟨hzero, ?_, ?_, fun v hv => ?_⟩
  · have e : relaxLength ε φ P κ = (∑' x, responseKernel φ P κ 0 x) ^ (1 / alphaExp ε) := by
      rw [← h3, ← Real.rpow_mul hL0, mul_one_div_cancel hα, Real.rpow_one]
    rw [e]
    exact hzero.rpow_const (.inl h.sum_pos.ne')
  · rw [invMobility, h2]
    exact (hzero.const_mul κ).inv₀ (mul_pos hκ h.sum_pos).ne'
  · obtain ⟨σ, hσ⟩ := exists_criticalSpectrum hε hg hg' hφ hv
    have e : responseForm φ P κ v = ∑' x, v x * ∑' y, v y * responseKernel φ P κ x y := by
      rw [responseForm, (hσ.summable κ hκ).tsum_prod]
      refine tsum_congr fun x => ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun y => by ring
    rw [e]
    exact (tendsto_form h hs hl hgap hv).congr fun q => by rw [hform, form_periodize hv]

end Phi44Eps.Proofs
