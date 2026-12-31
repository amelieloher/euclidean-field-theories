module

public import SigmaModel.Statements.Stiff.Locality
public import SigmaModel.Statements.Stiff.Marked
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Stiff.Inverse.Range
public import SigmaModel.Proofs.Stiff.PairFreeEnergy.General
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry

/-!
# The integral over the interpolation, for `PairFreeEnergy` (P2:L2690–2694)
The derivative in the interpolation of the spatial derivatives of the free energy is bounded by the
marked response, `EuclidMarkedResponse`, from the moments in `PairJetBounds`; then the mean value
inequality on `[0,1]` compares the two ends.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

namespace SigmaModel.PairFreeEnergy

/-- The decay rate of the comparison. It does not depend on the block side. -/
@[expose] noncomputable def responseRate (cstar Cstar η : ℝ) : ℝ :=
  min η (min cstar (Real.sqrt (cstar / (2 * (Cstar + 1))))) / 32

theorem responseRate_pos {cstar Cstar η : ℝ} (hc : 0 < cstar) (hC : 0 < Cstar) (hη : 0 < η) :
    0 < responseRate cstar Cstar η := by
  unfold responseRate
  have : 0 < Real.sqrt (cstar / (2 * (Cstar + 1))) := Real.sqrt_pos.2 (by positivity)
  exact div_pos (lt_min hη (lt_min hc this)) (by norm_num)

/-- The Euclidean rate in block units. -/
private theorem rate_eq {L γ a B : ℝ} (hL : 0 < L) :
    euclidRate (γ / L^2) (a / L) B / L⁻¹ = min a (Real.sqrt (γ / (2 * (B + 1)))) := by
  have hs : Real.sqrt (γ / L^2 / (2 * (B + 1))) = Real.sqrt (γ / (2 * (B + 1))) / L := by
    rw [div_right_comm, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL.le]
  rw [euclidRate, hs, div_inv_eq_mul, min_mul_of_nonneg _ _ hL.le]
  simp only [div_mul_cancel₀ _ hL.ne']

private theorem index_dist_le {g : Grid} (hg : g.Legal) (x y : g.X) :
    (siteDist (g.index x) (g.index y) : ℝ) ≤ 2 + (g.L : ℝ)⁻¹ * siteDist x y := by
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have h := Pred.Distance.finite_index_dist g hg x y
  have h' : (siteDist (g.index x) (g.index y) : ℝ) - 2 ≤ (siteDist x y : ℝ) / g.L := by
    apply (le_div_iff₀ hL).mpr
    rwa [mul_comm]
  rw [div_eq_mul_inv, mul_comm (siteDist x y : ℝ)] at h'
  linarith

/-- The exponential mass of the fine sites, seen from a block. -/
private theorem fine_mass {g : Grid} (hg : g.Legal) {r ρ : ℝ} (hr : 0 < r) (hρ : r ≤ ρ)
    (s : g.Y) :
    ∑ x : g.X, Real.exp (-ρ * siteDist s (g.index x)) ≤
      1 + ((g.L : ℝ) + 1)^2 * DriftHighPrediction.latticeExpSum r := by
  have h := CompactMinimumTools.fine_exp_mass g _
    (CompactMinimumComparison.block_card_bound g hg) hr s
  have h' (x : g.X) : Real.exp (-ρ * siteDist s (g.index x)) ≤
      Real.exp (-r * siteDist (g.index x) s) := by
    rw [Bg.PathGeometry.dist_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hρ) (Nat.cast_nonneg _))
  refine (Finset.sum_le_sum fun x _ => h' x).trans (h.trans ?_)
  push_cast
  linarith

/-- The comparison of the two ends of the interpolation, for spatial derivatives of order one to
seven at coordinate directions. The constant depends only on the data listed before the grid. -/
theorem interpolation_bound (h₄ : EuclidMarkedResponse.Stmt) {d L : ℕ} {cstar Cstar η : ℝ}
    (hc : 0 < cstar) (hC : 0 < Cstar) (hη : 0 < η) (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧ ∀ g : Grid, g.Legal → g.L = L → ∀ (b X Y : ℝ)
      (V₀ V₁ : Config g.Y (d+1)) (U : Set (PairLabel g d → ℝ))
      (W : (PairLabel g d → ℝ) → EuclidCoords g.X d → ℝ),
      0 < b → 0 ≤ X → 0 ≤ Y → EuclidFamily U W (cstar / (L : ℝ)^2) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, pairPoint g d t ∈ U) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ConditionalRange cstar Cstar (W (pairPoint g d t))) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        PairJetBounds V₀ V₁ W t (euclidLaw b (W (pairPoint g d t))) 16 X Y η) →
      ∀ m : ℕ, 1 ≤ m → m ≤ 7 → ∀ (label : Fin m → g.Y × Fin (d+1)) (i : Fin m),
        let F := fun t => euclidParamPartial (fun θ => euclidFreeEnergy b (W θ))
          (List.ofFn fun k => some (label k)) (pairPoint g d t)
        |F 1 - F 0| ≤ A * (1 + X)^15 * Y *
          Real.exp (-responseRate cstar Cstar η * changedDist V₀ V₁ (label i).1) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set r := responseRate cstar Cstar η with hrdef
  have hr : 0 < r := responseRate_pos hc hC hη
  set Q : ℝ := 1 + ((L : ℝ) + 1)^2 * DriftHighPrediction.latticeExpSum r with hQdef
  have hQ : 1 ≤ Q := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos hr).le)
  have key := fun m : Finset.Icc 1 7 => h₄ d m.1 (cstar / (L : ℝ)^2) (cstar / L) Cstar η 2
    (L : ℝ)⁻¹ Q (Finset.mem_Icc.1 m.2).1 (div_pos hc (pow_pos hLr 2)) (div_pos hc hLr) hC.le hη
    (by norm_num) (inv_pos.2 hLr) hQ
  choose A hA hresp using key
  have hsum : 0 ≤ ∑ m, A m := Finset.sum_nonneg fun m _ => (hA m).le
  refine ⟨∑ m, A m + 1, by linarith, ?_⟩
  intro g hg hgL b X Y V₀ V₁ U W hb hX hY hfam hU hrange hmom m hm1 hm7 label i F
  let _ := CompactMinimumTools.siteMetric g.fine
  let _ := CompactMinimumTools.siteMetric g.coarse
  have hm : m ∈ Finset.Icc 1 7 := Finset.mem_Icc.2 ⟨hm1, hm7⟩
  set q := changedDist V₀ V₁ (label i).1 with hq
  have hq0 : 0 ≤ q := changedDist_nonneg _ _ _
  have hρ : r ≤ min η (euclidRate (cstar / (L : ℝ)^2) (cstar / L) Cstar / (L : ℝ)⁻¹) /
      (4 * ((m + 1 : ℕ) : ℝ)) := by
    rw [rate_eq hLr, hrdef, responseRate]
    have hpos : 0 ≤ min η (min cstar (Real.sqrt (cstar / (2 * (Cstar + 1))))) :=
      le_min hη.le (le_min hc.le (Real.sqrt_nonneg _))
    refine div_le_div_of_nonneg_left hpos (by positivity) ?_
    exact_mod_cast (show 4 * (m + 1) ≤ 32 by omega)
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |euclidParamPartial (fun θ => euclidFreeEnergy b (W θ))
        (none :: List.ofFn fun k => some (label k)) (pairPoint g d t)| ≤
        (∑ m, A m + 1) * (1 + X)^15 * Y * Real.exp (-r * q) := by
    intro t ht
    obtain ⟨H, hH⟩ := ConditionalInverse.range_graph hc (hgL ▸ hL) hC.le (hrange t ht)
    have hH' : EuclidRange (W (pairPoint g d t)) H (cstar / L) Cstar := by
      simpa only [hgL] using hH
    have hμ := (EuclidNormalize.proof d _ b _ hb (hfam.2.1 _ (hU t ht))).2.2.1
    have h := hresp ⟨m, hm⟩ (ι := g.X) (κ := g.Y × Fin (d+1)) (S := g.Y) g.index Prod.fst
      (changedDist V₀ V₁) b X Y U W hb hX hY hfam
      (fun x y => by
        change (siteDist (g.index x) (g.index y) : ℝ) ≤ 2 + (L : ℝ)⁻¹ * siteDist x y
        exact hgL ▸ index_dist_le hg x y)
      (changedDist_nonneg V₀ V₁) (fun s s' => abs_changedDist_sub_le V₀ V₁ s s')
      (fun s => (fine_mass hg hr hρ s).trans_eq (by rw [hQdef, hgL]))
      (pairPoint g d t) (hU t ht) H hH'
      (fun J C hJC => by
        have hp : (2 * ((m + 1 : ℕ) : ℝ≥0)) ≤ 16 := by
          exact_mod_cast (show 2 * (m + 1) ≤ 16 by omega)
        obtain ⟨h₁, h₂⟩ := hmom t ht J C hJC
        refine ⟨fun hle => ?_, fun hle => ?_⟩
        · replace hle : J.length + C.length ≤ m + 1 := hle
          obtain ⟨hf, hb₁⟩ := h₁ (by omega)
          obtain ⟨hf', hle'⟩ := memLp_mono_exponent hp hf
          exact ⟨hf', fun s₁ hs₁ s₂ hs₂ => hle'.trans (hb₁ s₁ hs₁ s₂ hs₂)⟩
        · replace hle : J.length + C.length ≤ m := hle
          obtain ⟨hf, hb₂⟩ := h₂ (by omega)
          obtain ⟨hf', hle'⟩ := memLp_mono_exponent hp hf
          exact ⟨hf', fun s₁ hs₁ s₂ hs₂ s₃ hs₃ => hle'.trans (hb₂ s₁ hs₁ s₂ hs₂ s₃ hs₃)⟩)
      label i
    refine h.trans ?_
    have h1X : 1 ≤ 1 + X := by linarith
    have hAm : A ⟨m, hm⟩ ≤ ∑ m, A m + 1 :=
      (Finset.single_le_sum (fun j _ => (hA j).le) (Finset.mem_univ _)).trans
        (le_add_of_nonneg_right zero_le_one)
    have hpow : (1 + X)^(2*m+1) ≤ (1 + X)^15 := pow_le_pow_right₀ h1X (by omega)
    have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hρ) hq0)
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul hAm hpow (by positivity) (by linarith)) hY) hexp (Real.exp_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hY)
  have hL' := (EuclidLogDerivative.proof d _ b U W hb hfam).1
  have hpt : ∀ t : ℝ, pairPoint g d t = Pi.single none t := by
    intro t
    funext o
    cases o <;> simp [pairPoint]
  have hmv := abs_sub_le_of_coordDeriv (κ := PairLabel g d) none
    (G := euclidParamPartial (fun θ => euclidFreeEnergy b (W θ))
      (List.ofFn fun k => some (label k))) hfam.1.1
    (contDiffOn_paramPartial hfam.1.1 hL' _)
    (fun t ht => hpt t ▸ hU t ht)
    (fun t ht => hpt t ▸ hder t ht)
  simpa only [F, hpt] using hmv

end SigmaModel.PairFreeEnergy
