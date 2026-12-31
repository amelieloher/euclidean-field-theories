module

public import SigmaModel.Proofs.FieldLimit.Sobolev.Normalize
public import SigmaModel.Proofs.FieldLimit.Sobolev.CellInputs
public import SigmaModel.Proofs.FieldLimit.Sobolev.CellMoments
public import SigmaModel.Proofs.FieldLimit.Sobolev.Series
public import SigmaModel.Proofs.FieldLimit.Sobolev.Identify

/-! FieldSpinSobolevBound, L8280–L8297 with the log-free estimate
(L8099–L8103, L8139–L8143). -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal SchwartzMap

namespace SigmaModel

open FieldSobolev FieldPaths Bg Bg.DyadicNegativeSobolev

private theorem range_mono {n R : ℕ} {a β₀ β₁ β M₀ M₁ r B : ℝ}
    (hβ : β₀ ≤ β₁) (hM : M₀ ≤ M₁) (h : IsFieldRange n a β₁ M₁ β R r B) :
    IsFieldRange n a β₀ M₀ β R r B :=
  ⟨hβ.trans h.1, h.2.1, h.2.2.1, hM.trans h.2.2.2.1, hM.trans h.2.2.2.2.1,
    h.2.2.2.2.2⟩

private theorem fieldSpinSobolevBound_aux : FieldSpinSobolevBound.Stmt := by
  classical
  intro increments values n hn a ha
  obtain ⟨βᵢ, hβᵢ, HI⟩ := increments n hn a ha
  obtain ⟨βᵥ, hβᵥ, HV⟩ := values n hn a ha
  let β₀ := max βᵢ βᵥ
  refine ⟨β₀, hβᵢ.trans_le (le_max_left _ _), ?_⟩
  intro h hh T α hT hα hα₁ χ hχ hχc
  obtain ⟨ρ, z, L, ψ, hρ, hL, hψ, hψs, hs, hball, hgeo⟩ := cutoff_geometry χ hχc
  obtain ⟨c, hc, Hcell⟩ := normalize_cell_tests (a := z) hL
    (hχ.of_le (by simp)) hχc hs
  let χ₀ : E2 → ℝ := c⁻¹ • χ
  choose V hBV hL1 hsize using Hcell
  have hf (l : ℕ) (i : CellIndex l) : Integrable (cellTest z L χ₀ l i) := (hBV l i).2.1
  have hχ₀ : Integrable χ₀ := (hχ.continuous.integrable_of_hasCompactSupport hχc).smul _
  have hχ₀s : ∀ x ∉ fourierSquare z L, χ₀ x = 0 := by
    intro x hx
    have hnorm : ρ < ‖x‖ := lt_of_not_ge fun h => hx (hball (mem_closedBall_zero_iff.mpr h))
    simp [χ₀, hs x hnorm]
  obtain ⟨m, hm⟩ := exists_nat_gt (4 + 4 / α)
  have hm₄ : 4 ≤ m := by
    have hn' : (4 : ℝ) ≤ m := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hα]
    exact_mod_cast hn'
  let p : ℝ := 2 * m
  have hp : 8 ≤ p := by dsimp [p]; exact_mod_cast (show 8 ≤ 2 * m by omega)
  have hp₀ : 0 < p := by linarith
  have hpα : 8 / p < α := by
    apply (div_lt_iff₀ hp₀).2
    have h' := (div_lt_iff₀ hα).1 (show 4 / α < (m : ℝ) by linarith)
    dsimp [p]
    linarith
  have hep : ENNReal.ofReal p = 2 * (m : ℝ≥0∞) := by
    simp only [p, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  obtain ⟨Cᵢ, Mᵢ, hCᵢ, hMᵢ, Hᵢ⟩ := HI ρ hρ m (by omega)
  obtain ⟨Cᵥ, Mᵥ, hCᵥ, hMᵥ, Hᵥ⟩ := HV h hh T ρ hT hρ m (by omega)
  obtain ⟨D, hD, Hsup⟩ := spin_cell_sup p T Cᵥ Cᵢ hp hT hCᵥ hCᵢ
  obtain ⟨C, hC, Hseries⟩ := localized_cell_paths (n := n) (T := T) hL hα hα₁
    (by positivity : 0 ≤ 8 / p) hpα hD hψ hψs
  let M := max Mᵢ Mᵥ
  refine ⟨c ^ 2 * C, M, by positivity, hMᵢ.trans (le_max_left _ _), ?_⟩
  intro β R _ r B hr Ω _ P _ q hq X _hXm hX
  have hrᵢ : IsFieldRange n a βᵢ Mᵢ β R r B :=
    range_mono (le_max_left _ _) (le_max_left _ _) hr
  have hrᵥ : IsFieldRange n a βᵥ Mᵥ β R r B :=
    range_mono (le_max_right _ _) (le_max_right _ _) hr
  have hpath (l : ℕ) (i : CellIndex l) :=
    spin_test_path (r := r) (B := B) (T := T) hh hq (hf l i)
  choose U hUm hUeq using hpath
  have hUbound (l : ℕ) (i : CellIndex l) :
      eLpNorm (U l i) 2 P ≤
        ENNReal.ofReal (D * ((2 : ℝ) ^ (8 / p)) ^ l * ((l : ℝ) + 1) ^ 2) := by
    apply Hsup P (U l i) (hUm l i) l
    · intro t
      have hs₀ : 0 < ((2 : ℝ) ^ l)⁻¹ := by positivity
      have hs₁ : ((2 : ℝ) ^ l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hval := Hᵥ β R r B hrᵥ Ω P q hq (cellTest z L χ₀ l i) (V l i)
        ((2 : ℝ) ^ l)⁻¹ t (hBV l i) hs₀ hs₁ (hL1 l i)
        (by simpa only [inv_inv] using hsize l i) t.2
      simpa only [hUeq, hep, inv_inv] using hval
    · intro s t hd
      apply small_cell_increment hCᵢ.le (hf l i) (hsize l i) (U l i) (hUeq l i) _ s t hd
      intro t' δ ht' hδ hδ₁
      rw [hep]
      exact Hᵢ β R r B hrᵢ Ω P q hq (cellTest z L χ₀ l i) (V l i) t' δ
        (hBV l i) ht' hδ hδ₁
  have hcoh (l : ℕ) (i : CellIndex l) (o : Ω) (t : Icc 0 T) :
      U l i o t = ∑ j ∈ Finset.univ.filter (fun j => cellParent j = i),
        (cellSide L (l + 1) ^ 2 / cellSide L l ^ 2) • U (l + 1) j o t := by
    simp_rw [hUeq]
    exact anchored_cell_split hL hf (fun u => q u o) t l i
  have hgeo' (l : ℕ) (i : CellIndex (l + 3)) (o : Ω) (t : Icc 0 T) (x : E2)
      (hU : U (l + 3) i o t ≠ 0) (hx : x ∈ dyadicCell z L (l + 3) i) : ψ x = 1 := by
    by_contra hne
    have hz : ∀ y ∈ dyadicCell z L (l + 3) i, χ y = 0 :=
      fun y hy => not_not.mp fun hn' => hne (hgeo l i y x hy hx hn')
    have he : cellTest z L χ₀ (l + 3) i = 0 := by
      funext y
      by_cases hy : y ∈ dyadicCell z L (l + 3) i
      · exact cellTest_supported (by simp [χ₀, hz y hy])
      · simp [cellTest, hy]
    apply hU
    rw [hUeq, he]
    simp [fieldAnchoredValue]
  obtain ⟨Y, hYm, hlim⟩ := Hseries P U hUm hUbound hcoh hgeo'
  let X₀ : Ω → PathSpace n α T := fun o => ((c⁻¹ : ℝ) : ℂ) • X o
  have hX₀ (o : Ω) : IsCutoffPath χ₀ (anchoredField β r B h fun t => q t o) (X₀ o) :=
    cutoff_smul (hX o) c⁻¹
  have hEq := identify_spin_cutoff P q hL hχ₀ hχ₀s X₀ Y hX₀ U hUeq hlim
  exact scaled_path_moment P X Y hc hEq hYm

theorem FieldSpinSobolevBound.proof : FieldSpinSobolevBound.Stmt :=
  fieldSpinSobolevBound_aux

end SigmaModel
