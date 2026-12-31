module

public import YMFlow.M1.Proofs.Kcompare.Wsmooth
import YMFlow.Lib.Taylor.Taylor03

/-!
# Kcompare, helper: fields which agree near the links (Step 3(c))

`far_compare`: for a decomposition with termwise derivatives (`TorusTermwise`) and the bound
(e.everyfield) (`EveryFieldAt`), the second derivatives at `e₁, e₂` at two fields which agree on a set
`S` of links containing `e₁, e₂`, whose complement is at distance at least `R` from `e₁`, differ by at
most twice the right side of (e.everyfield).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ}

/-- A function which does not depend on the link `e₁` has a vanishing derivative in a direction
at `e₁`. -/
theorem dirDeriv_two_eq_zero {L : ℕ+} {f : Field (Torus L) (Lie N) → ℝ} {Y : Set (Link (Torus L))}
    (hdep : DependsOn f Y) (hf : ContDiff ℝ 2 f) (A : Field (Torus L) (Lie N))
    (e₁ e₂ : Link (Torus L)) (he : e₁ ∉ Y) (X₁ X₂ : Lie N) :
    dirDeriv f A ![e₁, e₂] ![X₁, X₂] = 0 := by
  unfold dirDeriv
  let h : ℝ → ℝ := fun r => f (A + r • atLink e₂ X₂)
  let π : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hfun : (fun t : Fin 2 → ℝ => f (A + ∑ i, t i • atLink ((![e₁, e₂] : Fin 2 → Link (Torus L)) i)
      ((![X₁, X₂] : Fin 2 → Lie N) i))) = h ∘ π := by
    funext t
    simp only [Fin.sum_univ_two, Function.comp, h, π, ContinuousLinearMap.proj_apply]
    apply hdep
    intro g hg
    have hne : g ≠ e₁ := fun h' => he (h' ▸ hg)
    simp [atLink, Pi.single_apply, hne]
  rw [hfun]
  have hh : ContDiffAt ℝ 2 h (π 0) := by
    have : ContDiff ℝ 2 h := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact this.contDiffAt
  rw [Lib.Taylor.iteratedFDeriv_comp_clm_at_Taylor π hh]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) ?_
  simp [π]

/-- **The comparison of two fields which agree near `e₁`** (Step 3(c)). -/
theorem far_compare {L : ℕ+} (d : Decomp (Torus L) N) (f : Field (Torus L) (Lie N) → ℝ)
    (hT : Data.TorusTermwise d f) {c' C' β : ℝ} (hEv : EveryFieldAt c' C' β d)
    (S : Set (Link (Torus L))) (A A' : Field (Torus L) (Lie N)) (hAA : ∀ e ∈ S, A e = A' e)
    (e₁ e₂ : Link (Torus L)) (X₁ X₂ : Lie N) (hX₁ : ‖X₁‖ ≤ 1) (hX₂ : ‖X₂‖ ≤ 1)
    (R : ℝ) (hR : 0 ≤ R) (hfar : ∀ g, g ∉ S → R ≤ (ldist e₁ g : ℝ)) :
    |dirDeriv f A ![e₁, e₂] ![X₁, X₂] - dirDeriv f A' ![e₁, e₂] ![X₁, X₂]| ≤
      2 * max (C' * β ^ C' * Real.exp (-(c' * R) / (1 + Real.log β ^ 2))) 0 := by
  classical
  set B := C' * β ^ C' * Real.exp (-(c' * R) / (1 + Real.log β ^ 2)) with hB
  obtain ⟨-, -, hsm, hder⟩ := hT
  obtain ⟨hsA, hdA⟩ := hder 2 (by norm_num) (by norm_num) A ![e₁, e₂] ![X₁, X₂]
  obtain ⟨hsA', hdA'⟩ := hder 2 (by norm_num) (by norm_num) A' ![e₁, e₂] ![X₁, X₂]
  set a := fun i => dirDeriv (d.term i) A ![e₁, e₂] ![X₁, X₂] with ha
  set b := fun i => dirDeriv (d.term i) A' ![e₁, e₂] ![X₁, X₂] with hb
  let bad : d.ι → Prop := fun i => e₁ ∈ d.supp i ∧ ∃ g ∈ d.supp i, R ≤ (ldist e₁ g : ℝ)
  -- the terms which do not reach the far links agree
  have hgood : ∀ i, ¬ bad i → a i = b i := by
    intro i hi
    by_cases h1 : e₁ ∈ d.supp i
    · have hsub : ∀ g ∈ d.supp i, g ∈ S := by
        intro g hg
        by_contra hgS
        exact hi ⟨h1, g, hg, hfar g hgS⟩
      simp only [ha, hb, dirDeriv]
      congr 2
      funext t
      apply d.dep i
      intro g hg
      simp only [Pi.add_apply]
      rw [hAA g (hsub g hg)]
    · have hc : ∀ i, ContDiff ℝ 2 (d.term i) := fun i =>
        (Lib.Taylor.contDiff_of_smoothSlices (hsm i)).of_le (by norm_num)
      simp only [ha, hb]
      rw [dirDeriv_two_eq_zero (d.dep i) (hc i) A e₁ e₂ h1, dirDeriv_two_eq_zero (d.dep i) (hc i) A' e₁ e₂ h1]
  -- the bound on one term
  have hone : ∀ (A₀ : Field (Torus L) (Lie N)) i,
      (‖dirDeriv (d.term i) A₀ ![e₁, e₂] ![X₁, X₂]‖₊ : ℝ≥0∞) ≤
        ∑' es : Fin 1 → Link (Torus L), dirDerivSup (d.term i) A₀ (Fin.cons e₁ es : Fin 2 → Link (Torus L)) := by
    intro A₀ i
    have hcons : (Fin.cons e₁ ![e₂] : Fin 2 → Link (Torus L)) = ![e₁, e₂] := by
      funext k; fin_cases k <;> rfl
    refine le_trans ?_ (ENNReal.le_tsum ![e₂])
    rw [hcons]
    have hXs : ∀ k, ‖(![X₁, X₂] : Fin 2 → Lie N) k‖ ≤ 1 := by
      intro k; fin_cases k
      · exact hX₁
      · exact hX₂
    exact le_iSup₂_of_le (f := fun (Xs : Fin 2 → Lie N) (_ : ∀ k, ‖Xs k‖ ≤ 1) =>
      (‖dirDeriv (d.term i) A₀ ![e₁, e₂] Xs‖₊ : ℝ≥0∞)) ![X₁, X₂] hXs le_rfl
  have hsum_bad : ∀ (A₀ : Field (Torus L) (Lie N)) (hs : Summable fun i => |dirDeriv (d.term i) A₀ ![e₁, e₂] ![X₁, X₂]|),
      ∑' i, Set.indicator {i | bad i} (fun i => |dirDeriv (d.term i) A₀ ![e₁, e₂] ![X₁, X₂]|) i ≤ max B 0 := by
    intro A₀ hs
    have hev := hEv.2 A₀ e₁ R hR 1 (by simp)
    have hsi : Summable (Set.indicator {i | bad i} fun i => |dirDeriv (d.term i) A₀ ![e₁, e₂] ![X₁, X₂]|) :=
      hs.indicator _
    have h1 : ENNReal.ofReal (∑' i, Set.indicator {i | bad i}
        (fun i => |dirDeriv (d.term i) A₀ ![e₁, e₂] ![X₁, X₂]|) i) ≤ ENNReal.ofReal B := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _) hsi]
      refine le_trans ?_ hev
      unfold everyFieldSum
      rw [← tsum_subtype_eq_of_support_subset (s := {i | bad i}) (fun i hi => by
        by_contra h
        exact hi (by simp [Set.indicator_of_notMem h]))]
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [Set.indicator_of_mem i.2]
      rw [show ENNReal.ofReal |dirDeriv (d.term i.1) A₀ ![e₁, e₂] ![X₁, X₂]| =
        (‖dirDeriv (d.term i.1) A₀ ![e₁, e₂] ![X₁, X₂]‖₊ : ℝ≥0∞) by
          rw [← Real.norm_eq_abs, ofReal_norm]; rfl]
      exact hone A₀ i.1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun i => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _),
      ENNReal.toReal_ofReal'] at h2
  -- the difference
  have hdiff : HasSum (fun i => a i - b i) (dirDeriv f A ![e₁, e₂] ![X₁, X₂] -
      dirDeriv f A' ![e₁, e₂] ![X₁, X₂]) := hdA.sub hdA'
  have hind : (fun i => a i - b i) = Set.indicator {i | bad i} (fun i => a i - b i) := by
    funext i
    by_cases hi : bad i
    · rw [Set.indicator_of_mem (show i ∈ {i | bad i} from hi)]
    · rw [Set.indicator_of_notMem (show i ∉ {i | bad i} from hi), hgood i hi, sub_self]
  rw [← hdiff.tsum_eq, hind]
  have hsA2 : Summable fun i => |a i| := hsA
  have hsB2 : Summable fun i => |b i| := hsA'
  have hsumab : Summable fun i => Set.indicator {i | bad i} (fun i => |a i|) i +
      Set.indicator {i | bad i} (fun i => |b i|) i := (hsA2.indicator _).add (hsB2.indicator _)
  calc |∑' i, Set.indicator {i | bad i} (fun i => a i - b i) i|
      ≤ ∑' i, |Set.indicator {i | bad i} (fun i => a i - b i) i| := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun i => Real.norm_eq_abs _))
        refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hsumab
        by_cases hi : bad i
        · simp only [Set.indicator_of_mem (show i ∈ {i | bad i} from hi), Real.norm_eq_abs]
          exact abs_sub _ _
        · simp [Set.indicator_of_notMem (show i ∉ {i | bad i} from hi)]
    _ ≤ ∑' i, (Set.indicator {i | bad i} (fun i => |a i|) i +
          Set.indicator {i | bad i} (fun i => |b i|) i) := by
        refine Summable.tsum_le_tsum (fun i => ?_) ?_ hsumab
        · by_cases hi : bad i
          · simp only [Set.indicator_of_mem (show i ∈ {i | bad i} from hi)]
            exact abs_sub _ _
          · simp [Set.indicator_of_notMem (show i ∉ {i | bad i} from hi)]
        · refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_) hsumab
          by_cases hi : bad i
          · simp only [Set.indicator_of_mem (show i ∈ {i | bad i} from hi)]
            exact abs_sub _ _
          · simp [Set.indicator_of_notMem (show i ∉ {i | bad i} from hi)]
    _ = ∑' i, Set.indicator {i | bad i} (fun i => |a i|) i +
          ∑' i, Set.indicator {i | bad i} (fun i => |b i|) i :=
        Summable.tsum_add (hsA2.indicator _) (hsB2.indicator _)
    _ ≤ max B 0 + max B 0 := add_le_add (hsum_bad A hsA) (hsum_bad A' hsA')
    _ = 2 * max B 0 := by ring

end YMFlow.M1.Kcompare
