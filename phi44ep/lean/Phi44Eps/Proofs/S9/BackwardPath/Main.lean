module

public import Phi44Eps.Statements.S9.BackwardPath
import Phi44Eps.Proofs.S9.BackwardPath.Bounds
import Phi44Eps.Proofs.S9.BackwardPath.Exists
import Phi44Eps.Proofs.S9.BackwardPath.LawBounds

/-!
# The backward path

The paper's Lemma 9.11 (`paper/phi44eps.tex`, line 3202). In the weak region the two-point function at the length `t` has a mass close to `1/d_t`, also with the weight `e^{c|y|/t}` for a small absolute `c` (`LawBounds.lean`). So the drift
has the rate `β = α + 1/100` in both situations (`Exists.lean`), and `Bounds.lean` gives the two properties of the path.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open BackPath

/-- **The backward path** (Lemma 9.11, `l.src.path`, `paper/phi44eps.tex`, line 3202). -/
theorem backwardPath : Phi44Eps.BackwardPath.Stmt := by
  obtain ⟨c₁, hc₁, T, hT, C₀, hC₀, C', hC', hsys⟩ := exists_systems
  obtain ⟨Cn, hCn⟩ := exists_noise
  obtain ⟨D, hD, hE⟩ := exists_isExt_blend
  obtain ⟨ψ, Pψ, hψ⟩ := KernelNorm.exists_locProfile
  filter_upwards [exists_twoPoint_mass (η := 1 / 1000) (by norm_num) T] with Cw hCw
  obtain ⟨c₂, hc₂, hK⟩ := hCw
  set c := min (min c₁ c₂) 1 with hcdef
  have hc : 0 < c := by positivity
  have hcc₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hcc₂ : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := min_le_right _ _
  refine ⟨c, hc, 4 * ((C' + 9) * Real.exp c * Real.exp c) * Pψ,
    fun p => max (sizeConst (1 * (63 * (C' + 1) / c)) (1 * (448 * C' / c) + 1) Cn p) (sizeConst (D * (63 * (C' + 1) / c)) (D * (448 * C' / c) + 1) Cn p), hK.mono ?_⟩
  rintro K - ⟨hTR, ε₀, hε₀, hmass⟩
  refine ⟨min ε₀ (1 / 5), by positivity, fun ε hε0 hεs => ?_⟩
  have hε : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε0, (hεs.trans_le (min_le_right _ _)).le⟩
  have hε₁ : ε < ε₀ := hεs.trans_le (min_le_left _ _)
  -- larger constants in part (ii)
  have hmono {X : Type} {B : BackwardSystem X} {C R₀ R : ℝ} {A A' : ℕ → ℝ} (hR₀ : 0 < R₀) (hA : ∀ p, A p ≤ A' p) (h : BackwardPathBounds B ε c C A R₀ R) : BackwardPathBounds B ε c C A' R₀ R := by
    refine ⟨h.tangent, fun Ω _ P M hM f hf U hU r hr => ?_⟩
    obtain ⟨F, h1, h2⟩ := h.size Ω P M hM f hf U hU r hr
    refine ⟨F, h1, fun p a b hp => ⟨(h2 p a b hp).1, (h2 p a b hp).2.trans (mul_le_mul_of_nonneg_right (hA p) (pow_nonneg ?_ p))⟩⟩
    have h3 := c2Amplitude_nonneg f a
    have h4 : 0 ≤ r / R := div_nonneg (hR₀.le.trans hr.1) (hR₀.le.trans (hr.1.trans hr.2))
    have h5 := Real.rpow_nonneg h4 (pathExponent ε)
    positivity
  constructor
  · intro N g lam O R₀ R₁ hS R hR hRR
    have hN0 (i : Fin 2) : 0 < N i := one_pos.trans_le (hS.one_le i)
    have hR₀ : 0 < R₀ := by
      have h1 : 0 < N 0 * R₀ := (one_pos.trans_le (hT.trans hTR)).trans_le (hS.start 0)
      exact pos_of_mul_pos_right h1 (hN0 0).le
    have hw (i : Fin 2) {u : ℝ} (hu : u ∈ Icc R₀ R) {t : ℝ} (ht : t ∈ Icc K.Rstar (N i * u)) : t ∈ {r | K.Rstar ≤ r ∧ ENNReal.ofReal r < ENNReal.ofReal (N i) * R₁} := by
      refine ⟨ht.1, (ENNReal.ofReal_le_ofReal (ht.2.trans (mul_le_mul_of_nonneg_left hu.2 (hN0 i).le))).trans_lt ?_⟩
      rw [ENNReal.ofReal_mul (hN0 i).le]
      exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 (hN0 i)).ne' ENNReal.ofReal_ne_top).2 hRR
    have hst (i : Fin 2) {u : ℝ} (hu : u ∈ Icc R₀ R) : K.Rstar ≤ N i * u := (hS.start i).trans (mul_le_mul_of_nonneg_left hu.1 (hN0 i).le)
    obtain ⟨p, ρ, κ, q, qb, Gb, m, cv, G, Q, H⟩ := (hsys c hc hcc₁ ε hε R₀ R hR₀ hR).1 N g lam O hS.one_le hS.param (fun i => hTR.trans (hS.start i))
      (fun i u hu => (hS.weak i _ (hw i hu ⟨hst i hu, le_rfl⟩)).chi_lt_top)
      (fun i u hu => hmass ε hε0 hε₁ (g i) (lam i) (hS.param i) _ (hst i hu) ((hS.weak i).mono fun t ht => hw i hu ht) c hc.le hcc₂)
    exact hmono hR₀ (fun p => le_max_left _ _) (H.backwardPathBounds hε hC₀ hC' hc hc1 rfl hR₀ hR isExt_id zero_le_one (by positivity) hψ fun Ω _ P M hM r hr b' => (hCn hε hR₀).1 N g lam O hM r hr b')
  · intro g lam R₀ R₁ hS R hR hRR
    have hR₀1 : 1 ≤ R₀ := hT.trans (hTR.trans hS.start)
    have hR₀ : 0 < R₀ := one_pos.trans_le hR₀1
    have hw {u : ℝ} (hu : u ∈ Icc R₀ R) {t : ℝ} (ht : t ∈ Icc K.Rstar u) : t ∈ {r | K.Rstar ≤ r ∧ ENNReal.ofReal r < R₁} := ⟨ht.1, (ENNReal.ofReal_le_ofReal (ht.2.trans hu.2)).trans_lt hRR⟩
    obtain ⟨p, ρ, κ, q, qb, Gb, m, cv, G, Q, H⟩ := (hsys c hc hcc₁ ε hε R₀ R hR₀ hR).2 g lam hS.param (hTR.trans hS.start) (fun u hu => (hS.weak _ (hw hu ⟨hS.start.trans hu.1, le_rfl⟩)).chi_lt_top)
      (fun u hu => hmass ε hε0 hε₁ g lam hS.param _ (hS.start.trans hu.1) (hS.weak.mono fun t ht => hw hu ht) c hc.le hcc₂)
    exact hmono hR₀ (fun p => le_max_right _ _) (H.backwardPathBounds hε hC₀ hC' hc hc1 rfl hR₀ hR hE hD (by linarith) hψ fun Ω _ P M hM r hr b' => (hCn hε hR₀).2 hR₀1 g lam hM r hr b')

end Phi44Eps.Proofs
