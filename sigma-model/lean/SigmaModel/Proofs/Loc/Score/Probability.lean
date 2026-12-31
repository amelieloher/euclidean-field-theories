module

public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Obs.Law.Normaliser
import Mathlib.MeasureTheory.Integral.Pi

/-! Output tails in the good event for `LocChordScore`, L3044. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocScore

private theorem cap_density_bound {n : ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hs : max 1 (2 * (n : ℝ)) ≤ Real.log b) (e v : Sph n)
    (hZ : c * b ^ (-((n : ℝ) - 1) / 2) ≤
      ∫ w : Sph n, Real.exp (-b * ‖(w : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n)
    (hv : (Real.sqrt b)⁻¹ * Real.log b ^ 8 < ‖(v : Amb n) - e‖) :
    Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2) /
      (∫ w : Sph n, Real.exp (-b * ‖(w : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n) ≤
      c⁻¹ * Real.exp (-(1 / 4) * Real.log b ^ 16) := by
  let l := Real.log b
  have hl : 1 ≤ l := (le_max_left _ _).trans hs
  have hn : 2 * (n : ℝ) ≤ l := (le_max_right _ _).trans hs
  have hbZ : 0 < c * b ^ (-((n : ℝ) - 1) / 2) := by positivity
  have hl0 : 0 ≤ l := by linarith
  have hr := Real.sqrt_pos.2 hb
  have hAbs : l ^ 8 < Real.sqrt b * ‖(v : Amb n) - e‖ := by
    rw [← div_eq_inv_mul] at hv
    exact (div_lt_iff₀' hr).mp hv
  have he : l ^ 16 ≤ b * ‖(v : Amb n) - e‖ ^ 2 := by
    have h := (sq_le_sq₀ (pow_nonneg hl0 _) (by positivity)).mpr hAbs.le
    rw [← pow_mul, mul_pow, Real.sq_sqrt hb.le] at h
    exact h
  have hl' : l ^ 2 ≤ l ^ 16 := pow_le_pow_right₀ hl (by norm_num)
  have hlog : (((n : ℝ) - 1) / 2) * l ≤ l ^ 16 / 4 := by
    nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hn)]
  calc
    _ ≤ Real.exp (-l ^ 16 / 2) / (c * b ^ (-((n : ℝ) - 1) / 2)) := by
      exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) hbZ hZ
    _ = c⁻¹ * Real.exp (-l ^ 16 / 2 + (((n : ℝ) - 1) / 2) * l) := by
      rw [Real.rpow_def_of_pos hb, Real.exp_add, div_eq_mul_inv, mul_inv, ← Real.exp_neg]
      have h : -(Real.log b * (-(↑n - 1) / 2)) = ((n : ℝ) - 1) / 2 * l := by
        dsimp [l]
        ring
      rw [h]
      ring
    _ ≤ _ := by
      gcongr
      linarith

private theorem outputCap_lintegral {n : ℕ} (hn : 2 ≤ n) {g : StepGrid} {b c : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hs : max 1 (2 * (n : ℝ)) ≤ Real.log b)
    (q : Lattice → Sph n) (e : Sph n)
    (he : (e : Amb n) = ‖g.mean (fun k => (q k : Amb n))‖⁻¹ •
      g.mean (fun k => (q k : Amb n)))
    (hm : 3 / 4 ≤ ‖g.mean (fun k => (q k : Amb n))‖)
    (hZ : c * b ^ (-((n : ℝ) - 1) / 2) ≤
      ∫ w : Sph n, Real.exp (-b * ‖(w : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n) :
    ∫⁻ v : Sph n, ENNReal.ofReal (g.blockKernel b (fun k => (q k : Amb n)) v)
      ∂(sphUnif n).restrict {v | (Real.sqrt b)⁻¹ * Real.log b ^ 8 < ‖(v : Amb n) - e‖} ≤
        ENNReal.ofReal (c⁻¹ * Real.exp (-(1 / 4) * Real.log b ^ 16)) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let S : Set (Sph n) := {v | (Real.sqrt b)⁻¹ * Real.log b ^ 8 < ‖(v : Amb n) - e‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((continuous_subtype_val.sub continuous_const).norm.measurable)
  rw [← lintegral_indicator hS]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal
    (c⁻¹ * Real.exp (-(1 / 4) * Real.log b ^ 16))) fun v => ?_).trans ?_
  · by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      apply ENNReal.ofReal_le_ofReal
      unfold StepGrid.blockKernel
      have hh : selector ‖g.mean (fun k => (q k : Amb n))‖ = 1 := by
        rw [selector, ite_eq_right (by linarith), ite_eq_left hm]
      simp only [hh, one_mul, sub_self, zero_mul, add_zero, ← he]
      exact cap_density_bound hc hb hs e v hZ hv
    · rw [Set.indicator_of_notMem hv]
      exact zero_le
  · simp

private theorem product_restrict_integral {α I : Type} [MeasurableSpace α] [Fintype I]
    (μ : Measure α) [SigmaFinite μ] (F : I → α → ℝ) (Y : I) (B : Set α)
    (hB : MeasurableSet B) (hF : ∀ Z, ∫ v, F Z v ∂μ = 1) :
    ∫ V, (∏ Z, F Z (V Z)) ∂(Measure.pi (fun _ : I => μ)).restrict {V | V Y ∈ B} =
      ∫ v, F Y v ∂μ.restrict B := by
  classical
  have hB' : MeasurableSet {V : I → α | V Y ∈ B} := (measurable_pi_apply Y) hB
  rw [← integral_indicator hB', ← integral_indicator hB]
  let f (Z : I) : α → ℝ := if Z = Y then B.indicator (F Z) else F Z
  have heq (V : I → α) :
      Set.indicator {V | V Y ∈ B} (fun W => ∏ Z, F Z (W Z)) V = ∏ Z, f Z (V Z) := by
    have hprod : (∏ Z, f Z (V Z)) =
        f Y (V Y) * ∏ Z ∈ Finset.univ.erase Y, F Z (V Z) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ Y)]
      congr 1
      exact Finset.prod_congr rfl fun Z hZ => by simp [f, (Finset.mem_erase.mp hZ).1]
    rw [hprod]
    by_cases hV : V Y ∈ B
    · rw [Set.indicator_of_mem (show V ∈ {V | V Y ∈ B} from hV)]
      simp only [f, ite_eq_left rfl, Set.indicator_of_mem hV]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ Y)).symm
    · rw [Set.indicator_of_notMem (show V ∉ {V | V Y ∈ B} from hV)]
      simp [f, Set.indicator_of_notMem hV]
  simp_rw [heq]
  rw [integral_fintype_prod_eq_prod f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ Y)]
  have hf : (∏ Z ∈ Finset.univ.erase Y, ∫ v, f Z v ∂μ) = 1 := by
    exact Finset.prod_eq_one fun Z hZ => by simp [f, (Finset.mem_erase.mp hZ).1, hF]
  simp only [hf, mul_one, f, ite_eq_left rfl]

private theorem outputMarginal_apply {X : TorusChain} {n : ℕ} (hn : 2 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ) {A : ℕ → ℝ}
    (hg : (g i).IsRegular A) (hb : 0 < b i) (q : Config (X.Grp i) n)
    (Y : X.Grp (i + 1)) (B : Set (Sph n)) (hB : MeasurableSet B) :
    ∫⁻ V, ENNReal.ofReal (X.locTransition g b i q V)
      ∂(productUnif (X.Grp (i + 1)) n).restrict {V | V Y ∈ B} =
    ∫⁻ v, ENNReal.ofReal ((g i).blockKernel (b i)
      (fun k => (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) v)
      ∂(sphUnif n).restrict B := by
  classical
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let U := productUnif (X.Grp (i + 1)) n
  let : IsProbabilityMeasure U := by
    unfold U productUnif
    infer_instance
  let F (Z : X.Grp (i + 1)) (v : Sph n) :=
    (g i).blockKernel (b i) (fun k =>
      (q ((X.per i).siteOf (g i) (X.per (i + 1)) Z k) : Amb n)) v
  have hF (Z : X.Grp (i + 1)) := (BlockKernel.proof n (g i) A (b i) hn hg hb).2
    (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Z k))
  have hm (Z : X.Grp (i + 1)) : ∫ v, F Z v ∂sphUnif n = 1 := (hF Z).2
  have ht := LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof A hn i hg hb
  have hpair : Continuous (fun V : Config (X.Grp (i + 1)) n => (q, V)) :=
    continuous_const.prodMk continuous_id
  have hct := ht.comp hpair
  change Continuous (fun V => X.locTransition g b i q V) at hct
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hi : Integrable (fun V => X.locTransition g b i q V) U :=
    hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiY : Integrable (F Y) (sphUnif n) := by
    apply Integrable.of_integral_ne_zero
    rw [hm]
    norm_num
  let E : Set (Config (X.Grp (i + 1)) n) := {V | V Y ∈ B}
  change ∫⁻ V, ENNReal.ofReal (X.locTransition g b i q V) ∂U.restrict E =
    ∫⁻ v, ENNReal.ofReal (F Y v) ∂(sphUnif n).restrict B
  have hI : Integrable (X.locTransition g b i q) (U.restrict E) := hi.integrableOn
  have hIY : Integrable (F Y) ((sphUnif n).restrict B) := hiY.integrableOn
  have hPos : ∀ᵐ V ∂U.restrict E, 0 ≤ X.locTransition g b i q V :=
    ae_of_all _ fun V =>
      (LocHistoryProof.transition_pos X g b BlockKernel.proof A hn i hg hb q V).le
  have hPosY : ∀ᵐ v ∂(sphUnif n).restrict B, 0 ≤ F Y v :=
    ae_of_all _ fun v => ((hF Y).1 v).le
  rw [← ofReal_integral_eq_lintegral_ofReal hI hPos,
    ← ofReal_integral_eq_lintegral_ofReal hIY hPosY]
  apply congrArg ENNReal.ofReal
  exact product_restrict_integral (sphUnif n) F Y B hB hm


private theorem history_pair_lintegral {X : TorusChain} {n J : ℕ} (hn : 3 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) {A : ℕ → ℝ}
    (hT : X.IsCompatible g J) (hreg : ∀ j < J, (g j).IsRegular A ∧ 0 < b j)
    (i : Fin J) (F : Config (X.Grp i) n → Config (X.Grp (i + 1)) n → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p, F (p i.castSucc) (p i.succ) ∂X.locHistoryLaw g b β J =
    ∫⁻ q, ∫⁻ V, ENNReal.ofReal (X.locTransition g b i q V) * F q V
      ∂productUnif (X.Grp (i + 1)) n ∂X.locMarginal g b β i := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let m := i.val
  let : IsProbabilityMeasure (productUnif (X.Grp (m + 1)) n) := by
    unfold productUnif
    infer_instance
  let S : X.LocHistory (m + 1) n → ℝ≥0∞ :=
    fun q => F (q (Fin.last m).castSucc) (q (Fin.last m).succ)
  have hS : Measurable S := by
    let read (q : X.LocHistory (m + 1) n) := (q (Fin.last m).castSucc, q (Fin.last m).succ)
    change Measurable (Function.uncurry F ∘ read)
    exact hF.comp
      ((measurable_pi_apply (Fin.last m).castSucc).prodMk (measurable_pi_apply (Fin.last m).succ))
  have hm : m + 1 ≤ J := i.isLt
  have hs := LocHistoryRestriction.proof n hn g A b β J X hT hreg (m + 1) hm
  have hcast (p : X.LocHistory J n) :
      S (fun k => p (Fin.castLE (Nat.succ_le_succ hm) k)) = F (p i.castSucc) (p i.succ) := by
    have h₁ : Fin.castLE (Nat.succ_le_succ hm) (Fin.last m).castSucc = i.castSucc := Fin.ext rfl
    have h₂ : Fin.castLE (Nat.succ_le_succ hm) (Fin.last m).succ = i.succ := Fin.ext rfl
    change F (p (Fin.castLE (Nat.succ_le_succ hm) (Fin.last m).castSucc))
      (p (Fin.castLE (Nat.succ_le_succ hm) (Fin.last m).succ)) = _
    rfl
  calc
    _ = ∫⁻ q, S q ∂X.locHistoryLaw g b β (m + 1) := by
      rw [← hs, lintegral_map hS (Measurable.of_eval fun k => measurable_pi_apply _)]
      simp_rw [hcast]
    _ = _ := by
      rw [LocHistoryProof.lintegral_history_succ X g b β BlockKernel.proof A
        (by omega : 2 ≤ n) (fun j hj => hreg j (hj.trans_le hm)) S hS]
      have hMs : Measurable (fun q : Config (X.Grp m) n =>
          ∫⁻ V, ENNReal.ofReal (X.locTransition g b m q V) * F q V
            ∂productUnif (X.Grp (m + 1)) n) := by
        have hh := LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof A
          (by omega : 2 ≤ n) i (hreg i i.isLt).1 (hreg i i.isLt).2
        exact (hh.measurable.ennreal_ofReal.mul hF).lintegral_prod_right
      have hLast : (X.locHistoryLaw (n := n) g b β m).map (fun q => q (Fin.last m)) =
          X.locMarginal g b β i :=
        LocHistoryProof.history_terminal X g b β BlockKernel.proof A (by omega : 2 ≤ n)
          (fun j hj => hreg j (hj.trans i.isLt))
      rw [← hLast]
      let P (q : Config (X.Grp m) n) :=
        ∫⁻ V, ENNReal.ofReal (X.locTransition g b m q V) * F q V ∂productUnif (X.Grp (m + 1)) n
      change _ = ∫⁻ q, P q ∂(X.locHistoryLaw g b β m).map (fun q => q (Fin.last m))
      rw [lintegral_map (μ := X.locHistoryLaw g b β m) (f := P) hMs
        (measurable_pi_apply (Fin.last m))]
      simp only [S, P, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

/-- The mean in the observation of a specified block. -/
@[expose] noncomputable def observationMean {X : TorusChain} {n : ℕ} (g : ℕ → StepGrid) (i : ℕ)
    (q : Config (X.Grp i) n) (Y : X.Grp (i + 1)) : Amb n :=
  (g i).mean (fun k => (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n))

private theorem observationMean_continuous {X : TorusChain} {n : ℕ} (g : ℕ → StepGrid) (i : ℕ)
    (Y : X.Grp (i + 1)) :
    Continuous (fun q : Config (X.Grp i) n => observationMean g i q Y) := by
  unfold observationMean StepGrid.mean
  refine continuous_finsetSum _ fun k _ => ?_
  have h : Continuous (fun q : Config (X.Grp i) n =>
      (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply _)
  exact h.const_smul ((g i).weight k)

/-- The bad output on the mean branch of one block. -/
def badMeanOutput {X : TorusChain} {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (Y : X.Grp (i + 1)) : Set (Config (X.Grp i) n × Config (X.Grp (i + 1)) n) :=
  {p | 3 / 4 ≤ ‖observationMean g i p.1 Y‖ ∧ (Real.sqrt (b i))⁻¹ * Real.log (b i) ^ 8 <
    ‖(p.2 Y : Amb n) - ‖observationMean g i p.1 Y‖⁻¹ • observationMean g i p.1 Y‖}

theorem badMeanOutput_measurable {X : TorusChain} {n : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ) (Y : X.Grp (i + 1)) :
    MeasurableSet (badMeanOutput (n := n) g b i Y) := by
  let read (p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n) :=
    observationMean g i p.1 Y
  have hread : Measurable read := (observationMean_continuous g i Y).measurable.comp measurable_fst
  have hv : Measurable (fun p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n => (p.2 Y : Amb n)) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply Y).comp measurable_snd)
  exact (measurableSet_le measurable_const hread.norm).inter
    (measurableSet_lt measurable_const (hv.sub (hread.norm.inv.smul hread)).norm)

theorem badMeanOutput_history_bound {X : TorusChain} {n J : ℕ} (hn : 3 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) {A : ℕ → ℝ}
    (hT : X.IsCompatible g J) (hreg : ∀ j < J, (g j).IsRegular A ∧ 0 < b j)
    (i : Fin J) (Y : X.Grp (i.val + 1)) {c : ℝ} (hc : 0 < c)
    (hs : max 1 (2 * (n : ℝ)) ≤ Real.log (b i))
    (hZ : ∀ e : Sph n, c * b i ^ (-((n : ℝ) - 1) / 2) ≤
      ∫ v : Sph n, Real.exp (-(b i) * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n) :
    X.locHistoryLaw g b β J
      {p | (p i.castSucc, p i.succ) ∈ badMeanOutput (n := n) g b i Y} ≤
      ENNReal.ofReal (c⁻¹ * Real.exp (-(1 / 4) * Real.log (b i) ^ 16)) := by
  classical
  let E := badMeanOutput (n := n) g b i Y
  let μ := X.locHistoryLaw (n := n) g b β J
  let ν := X.locMarginal (n := n) g b β i
  let D := ENNReal.ofReal (c⁻¹ * Real.exp (-(1 / 4) * Real.log (b i) ^ 16))
  let w (p : X.LocHistory J n) := (p i.castSucc, p i.succ)
  let F (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :=
    E.indicator (fun _ => (1 : ℝ≥0∞)) (q, V)
  have hE := badMeanOutput_measurable (n := n) g b i Y
  have hw := ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ) :
    Measurable w)
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (E.indicator fun _ => (1 : ℝ≥0∞))
    exact measurable_const.indicator hE
  have he : μ (w ⁻¹' E) = ∫⁻ p, F (p i.castSucc) (p i.succ) ∂μ := by
    rw [← lintegral_indicator_one (hw hE)]
    refine lintegral_congr fun p => ?_
    change (w ⁻¹' E).indicator (fun _ => 1) p = E.indicator (fun _ => 1) (w p)
    rfl
  change μ (w ⁻¹' E) ≤ D
  rw [he, history_pair_lintegral hn g b β hT hreg i F hF]
  let : IsProbabilityMeasure ν :=
    ((LocHistoryMarginals.proof n hn g A b β J X hT hreg).2 i.castSucc).2.2.1
  calc
    _ ≤ ∫⁻ _ : Config (X.Grp i) n, D ∂ν := by
      apply lintegral_mono
      intro q
      let m := observationMean g i q Y
      by_cases hm : 3 / 4 ≤ ‖m‖
      · let e : Sph n := ⟨‖m‖⁻¹ • m, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (by linarith : ‖m‖ ≠ 0)]⟩
        let B : Set (Sph n) := {v | (Real.sqrt (b i))⁻¹ * Real.log (b i) ^ 8 < ‖(v : Amb n) - e‖}
        have hB : MeasurableSet B := measurableSet_lt measurable_const
          ((continuous_subtype_val.sub continuous_const).norm.measurable)
        let S : Set (Config (X.Grp (i + 1)) n) := {V | V Y ∈ B}
        have hS : MeasurableSet S := (measurable_pi_apply Y) hB
        have hF' (V : Config (X.Grp (i + 1)) n) : F q V = S.indicator (fun _ => 1) V := by
          unfold F
          have h : (q, V) ∈ E ↔ V ∈ S := by
            change (3 / 4 ≤ ‖m‖ ∧ (Real.sqrt (b i))⁻¹ * Real.log (b i) ^ 8 <
              ‖(V Y : Amb n) - (e : Amb n)‖) ↔ V Y ∈ B
            exact and_iff_right hm
          simp only [Set.indicator, h]
        simp_rw [hF']
        have heq (V : Config (X.Grp (i + 1)) n) :
            ENNReal.ofReal (X.locTransition g b i q V) * S.indicator (fun _ => 1) V =
              S.indicator (fun V => ENNReal.ofReal (X.locTransition g b i q V)) V := by
          by_cases hVS : V ∈ S <;> simp [Set.indicator, hVS]
        simp_rw [heq]
        rw [lintegral_indicator hS, outputMarginal_apply (by omega : 2 ≤ n) g b i
          (hreg i i.isLt).1 (hreg i i.isLt).2 q Y B hB]
        exact outputCap_lintegral (by omega) hc (hreg i i.isLt).2 hs _ e rfl hm (hZ e)
      · have hz (V : Config (X.Grp (i + 1)) n) : F q V = 0 := by
          apply Set.indicator_of_notMem
          exact fun h => hm h.1
        simp only [hz, mul_zero, lintegral_zero, zero_le]
    _ = D := by simp

open Classical in
theorem keepMeanOutputs {X : TorusChain} {n J : ℕ} (hn : 3 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) {A : ℕ → ℝ}
    (hT : X.IsCompatible g J) (hreg : ∀ j < J, (g j).IsRegular A ∧ 0 < b j)
    (i : Fin J) (S : Finset (X.Grp (i + 1))) {Q : Set (Config (X.Grp i) n)}
    (hQ : MeasurableSet Q) {c : ℝ} (hc : 0 < c)
    (hs : max 1 (2 * (n : ℝ)) ≤ Real.log (b i))
    (hZ : ∀ e : Sph n, c * b i ^ (-((n : ℝ) - 1) / 2) ≤
      ∫ v : Sph n, Real.exp (-(b i) * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n)
    (hBranch : ∀ q ∈ Q, ∀ Y ∈ S, 3 / 4 ≤ ‖observationMean g i q Y‖) :
    ∃ good : Set (X.LocHistory J n), MeasurableSet good ∧
      X.locHistoryLaw g b β J goodᶜ ≤ X.locMarginal g b β i Qᶜ +
        (S.card : ℝ≥0∞) * ENNReal.ofReal (c⁻¹ * Real.exp (-(1 / 4) * Real.log (b i) ^ 16)) ∧
      ∀ p ∈ good, p i.castSucc ∈ Q ∧ ∀ Y ∈ S,
        ‖(p i.succ Y : Amb n) - ‖observationMean g i (p i.castSucc) Y‖⁻¹ •
          observationMean g i (p i.castSucc) Y‖ ≤ (Real.sqrt (b i))⁻¹ * Real.log (b i) ^ 8 := by
  let μ := X.locHistoryLaw (n := n) g b β J
  let qread (p : X.LocHistory J n) := p i.castSucc
  let read (p : X.LocHistory J n) := (p i.castSucc, p i.succ)
  let B (Y : X.Grp (i + 1)) := read ⁻¹' badMeanOutput (n := n) g b i Y
  let H := qread ⁻¹' Qᶜ ∪ ⋃ Y ∈ S, B Y
  have hqread : Measurable qread := measurable_pi_apply _
  have hread : Measurable read := hqread.prodMk (measurable_pi_apply _)
  have hB (Y : X.Grp (i + 1)) : MeasurableSet (B Y) :=
    hread (badMeanOutput_measurable g b i Y)
  have hH : MeasurableSet H := (hqread hQ.compl).union
    (MeasurableSet.biUnion S.finite_toSet.countable fun Y _ => hB Y)
  refine ⟨Hᶜ, hH.compl, ?_, ?_⟩
  · rw [compl_compl]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Measure.map_apply hqread hQ.compl]
      rw [(LocHistoryMarginals.proof n hn g A b β J X hT hreg).2 i.castSucc |>.2.2.2]
      exact le_rfl
    · refine (measure_biUnion_finset_le S B).trans ?_
      calc
        _ ≤ ∑ Y ∈ S, ENNReal.ofReal (c⁻¹ * Real.exp (-(1 / 4) * Real.log (b i) ^ 16)) :=
          Finset.sum_le_sum fun Y _ => badMeanOutput_history_bound hn g b β hT hreg i Y hc hs hZ
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · intro p hp
    have hq : qread p ∈ Q := by
      by_contra h
      exact hp (Or.inl h)
    refine ⟨hq, fun Y hY => le_of_not_gt fun h' => ?_⟩
    apply hp
    exact Or.inr (Set.mem_iUnion.mpr ⟨Y, Set.mem_iUnion.mpr ⟨hY, hBranch _ hq Y hY, h'⟩⟩)

end SigmaModel.LocScore

