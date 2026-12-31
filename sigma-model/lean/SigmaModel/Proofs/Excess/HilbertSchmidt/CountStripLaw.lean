module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.PathMarginal
public import SigmaModel.Proofs.Excess.HilbertSchmidt.TorusRows

/-! `CountStripLaw`, L7295–L7302. Push the unnormalized torus law onto the retained
rows and use the cyclic trace for its mass. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open ExcessHilbertSchmidt

noncomputable section

private theorem closedPath_cycle {X : Type*} (a : ℕ) (k : X × X → ℝ)
    (q : Fin (a + 1) → X) :
    closedPath k k q = ∏ i : Fin (a + 1), k (q i, q (Bg.cycleNext i)) := by
  change (∏ i : Fin a, k (q i.castSucc, q i.succ)) * k (q (Fin.last a), q 0) = _
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hi : Bg.cycleNext i.castSucc = i.succ := by
      apply Fin.ext
      change (i.val + 1) % (a + 1) = i.val + 1
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    rw [hi]
  · have hlast : Bg.cycleNext (Fin.last a) = 0 := by
      apply Fin.ext
      exact Nat.mod_self _
    rw [hlast]

private def torusWeight {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ)
    (q : Config (Site t w) n) : ℝ :=
  Real.exp (-torusEnergy β q)

private def unnormalizedTorus {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ) :
    Measure (Config (Site t w) n) :=
  (productUnif (Site t w) n).withDensity (fun q => ENNReal.ofReal (torusWeight β q))

private theorem unnormalizedTorus_mass {n t w : ℕ} [NeZero t] [NeZero w] (hn : 0 < n)
    (β : ℝ) :
    unnormalizedTorus (n := n) (t := t) (w := w) β Set.univ =
      ENNReal.ofReal (partitionFn β t w n) := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif (Site t w) n) := by
    unfold productUnif
    infer_instance
  have hc : Continuous (torusWeight (n := n) (t := t) (w := w) β) :=
    (continuous_energyOn β Finset.univ).neg.rexp
  have hi := hc.integrable_of_hasCompactSupport (μ := productUnif (Site t w) n)
    (HasCompactSupport.of_compactSpace _)
  rw [unnormalizedTorus, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  rfl

private theorem normalized_cycle_weight {n w m : ℕ} [NeZero w] [NeZero (m + 1)] {β : ℝ}
    (D : CountSpectrum n β w) (q : Config (Site (m + 1) w) n) :
    let k := fun p : Row n w × Row n w => D.kernel 1 p.1 p.2
    closedPath k k (torusRows q) = torusWeight β q / ‖D.operator‖ ^ (m + 1) := by
  dsimp only
  rw [closedPath_cycle]
  simp only [CountSpectrum.kernel, Bg.kernelPow, pow_one, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [cyclic_row_weight]
  simp only [torusWeight, pow_succ]

private theorem fullPath_measure {n w m : ℕ} [NeZero w] [NeZero (m + 1)] {β : ℝ}
    (hn : 0 < n) (D : CountSpectrum n β w) :
    let ν := productUnif (Fin w) n
    let k := fun p : Row n w × Row n w => D.kernel 1 p.1 p.2
    (Measure.pi fun _ : Fin (m + 1) => ν).withDensity
      (fun q => ENNReal.ofReal (closedPath k k q)) =
      (ENNReal.ofReal (‖D.operator‖ ^ (m + 1)))⁻¹ •
        (unnormalizedTorus β).map (torusRows (t := m + 1)) := by
  have := isProbabilityMeasure_rows hn w
  let k (p : Row n w × Row n w) := D.kernel 1 p.1 p.2
  let f (q : Fin (m + 1) → Row n w) := ENNReal.ofReal (closedPath k k q)
  let c := (ENNReal.ofReal (‖D.operator‖ ^ (m + 1)))⁻¹
  have hf : Measurable f := (continuous_closedPath (continuous_kernel D le_rfl)
    (continuous_kernel D le_rfl)).measurable.ennreal_ofReal
  have hG : Measurable (fun q : Config (Site (m + 1) w) n =>
      ENNReal.ofReal (torusWeight β q)) :=
    (continuous_energyOn β Finset.univ).neg.rexp.measurable.ennreal_ofReal
  have hrows := measurePreserving_torusRows (t := m + 1) (w := w) hn
  have hF : f ∘ torusRows = c • (fun q => ENNReal.ofReal (torusWeight β q)) := by
    funext q
    change ENNReal.ofReal (closedPath k k (torusRows q)) = c * ENNReal.ofReal (torusWeight β q)
    rw [normalized_cycle_weight D q, ENNReal.ofReal_div_of_pos (pow_pos D.norm_pos _),
      ENNReal.div_eq_inv_mul]
  change _ = c • (unnormalizedTorus β).map _
  rw [← Bg.LawTower.map_withDensity_comp hrows hf, hF, withDensity_smul _ hG,
    Measure.map_smul _ hrows.measurable.aemeasurable]
  rfl

private theorem strip_measure {n w : ℕ} {β : ℝ} [NeZero w] (hn : 0 < n)
    (D : CountSpectrum n β w) (a d : ℕ) [NeZero (a + (d + 1))] :
    let ν := Measure.pi fun _ : Fin (a + 1) => productUnif (Fin w) n
    let density := fun q => ENNReal.ofReal (D.stripWeight (D.kernel (d + 1)) q)
    ν.withDensity density =
      (ENNReal.ofReal (‖D.operator‖ ^ (a + (d + 1))))⁻¹ •
        (unnormalizedTorus β).map (countStripRestrict (a := a) (b := d + 1)) := by
  let := isProbabilityMeasure_rows hn w
  let ν := productUnif (Fin w) n
  let k (j : ℕ) (p : Row n w × Row n w) := D.kernel (j + 1) p.1 p.2
  let π := prefixRows (X := Row n w) (a := a) (t := a + (d + 1)) (by omega)
  let c := (ENNReal.ofReal (‖D.operator‖ ^ (a + (d + 1))))⁻¹
  have hπ : Measurable π := measurable_prefixRows _
  have hr := (measurePreserving_torusRows (t := a + (d + 1)) (w := w) hn).measurable
  have hrestrict : countStripRestrict (n := n) (a := a) (b := d + 1) (w := w) =
      π ∘ torusRows := by
    rw [restrict_torusRows (a := a) (b := d + 1) (by omega)]
    rfl
  have hpath := map_closedPath_prefix (μ := ν) k (fun j => continuous_kernel D (by omega))
    (kernel_nonneg D) (kernel_succ_left D) a d 0
  have hfull := fullPath_measure (m := a + d) hn D
  calc
    _ = ((Measure.pi fun _ : Fin (a + d + 1) => ν).withDensity
          (fun q => ENNReal.ofReal (closedPath (k 0) (k 0) q))).map π := by
      have hd (q : Fin (a + 1) → Row n w) :
          closedPath (k 0) (k d) q = D.stripWeight (D.kernel (d + 1)) q := rfl
      rw [Nat.zero_add] at hpath
      simp only [hd] at hpath
      exact hpath.symm
    _ = _ := by
      change Measure.map π _ = c • _
      rw [hfull, Measure.map_smul _ hπ.aemeasurable, Measure.map_map hπ hr, hrestrict]
      rfl

theorem CountStripLaw.proof : CountStripLaw.Stmt := by
  intro n hn β hβ a b w _ _ ht hw hb D
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  let t := a + (d + 1)
  let ν := Measure.pi fun _ : Fin (a + 1) => productUnif (Fin w) n
  let density (q : Fin (a + 1) → Row n w) :=
    ENNReal.ofReal (D.stripWeight (D.kernel (d + 1)) q)
  let c : ℝ≥0∞ := (ENNReal.ofReal (‖D.operator‖ ^ t))⁻¹
  let π := countStripRestrict (n := n) (a := a) (b := d + 1) (w := w)
  have hπ : Measurable π := by
    have h : a + 1 ≤ a + (d + 1) := by omega
    rw [show π = _ from restrict_torusRows (a := a) (b := d + 1) (w := w) h]
    exact (measurable_prefixRows h).comp
      (measurePreserving_torusRows (t := t) (w := w) (by omega : 0 < n)).measurable
  have hstrip : ν.withDensity density = c • (unnormalizedTorus β).map π :=
    strip_measure (by omega) D a d
  have hc : 0 < ‖D.operator‖ ^ t := pow_pos D.norm_pos _
  constructor
  · calc
      (∫⁻ q, density q ∂ν) = (ν.withDensity density) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = c * ENNReal.ofReal (partitionFn β t w n) := by
        rw [hstrip, Measure.smul_apply, Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ,
          unnormalizedTorus_mass (by omega : 0 < n)]
        rfl
      _ = ENNReal.ofReal (1 + D.excited (t : ℝ)) := by
        rw [← partition_div_norm_pow hn hβ hw D t ht, ENNReal.ofReal_div_of_pos hc,
          ENNReal.div_eq_inv_mul]
  · calc
      _ = normalize ((unnormalizedTorus β).map π) := Bg.LawTower.normalize_map _ hπ
      _ = normalize (c • (unnormalizedTorus β).map π) :=
        (Bg.LawTower.normalize_smul _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hc))).symm
      _ = normalize (ν.withDensity density) := congrArg normalize hstrip.symm

end

end SigmaModel
