module

public import Phi44Eps.Statements.S10.Calculus
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.TreeMass
import Phi44Eps.Proofs.S10.Calculus.Weights

/-!
# Lemma 10.6 (ii): trees

Paper `paper/phi44eps.tex`, line 3572 (statement) and 3604–3612 (proof). For fixed displacements of the other edges the form is `η₁[q,q']`, where `q` and `q'` are products of translated unit
tests. The localisation of `η₁` gives the bound after integration over the centres and then over the displacements.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open KernelNorm

variable {m : ℕ}

/-- The labels on the two sides of the first edge. -/
private def side (I : Finset (Fin m)) : Fin 2 → Finset (Fin m) := ![Iᶜ, I]

/-- The products `q'` and `q` of line 3608 for the displacements `y`. -/
private def sideTests (I : Finset (Fin m)) (q : Fin m → Space → ℝ) (y : Fin m → Space) : Fin 2 → Space → ℝ := fun k z => ∏ i ∈ side I k, q i (z + y i)

/-- The points of the configuration if the ends of the first edge are at `b`. -/
private def treePoints (I : Finset (Fin m)) (b : Fin 2 → Space) (y : Fin m → Space) : Fin m → Space := fun i => b (if i ∈ I then 1 else 0) + y i

private theorem prod_side {M : Type*} [CommMonoid M] (I : Finset (Fin m)) (f : Fin 2 → Fin m → M) :
    ∏ k, ∏ i ∈ side I k, f k i = ∏ i, f (if i ∈ I then 1 else 0) i := by
  rw [Fin.prod_univ_two, ← Finset.prod_mul_prod_compl I, mul_comm]
  simp only [side, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]

private theorem measurable_treePoints (I : Finset (Fin m)) : Measurable fun p : (Fin 2 → Space) × (Fin m → Space) => treePoints I p.1 p.2 := by
  unfold treePoints
  fun_prop

private theorem isTuple_sideTests {I : Finset (Fin m)} (hI : I.Nonempty) {a : Fin m → Space} {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i))
    (y : Fin m → Space) : IsTuple (sideTests I q y) 1 1 := by
  have hc (k : Fin 2) : Continuous (sideTests I q y k) := continuous_finsetProd _ fun i _ => (hq i).contDiff.continuous.comp (by fun_prop)
  refine ⟨hc, le_rfl, fun k z => ?_, ?_⟩
  · unfold sideTests
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => unitTest_abs_le (hq i) _
  · obtain ⟨i, hi⟩ := hI
    have h1 : Integrable (q i) := (hq i).contDiff.continuous.integrable_of_hasCompactSupport (unitTest_compact (hq i))
    refine (h1.comp_add_right (y i)).abs.mono' (hc 1).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have h2 : side I 1 = I := rfl
    unfold sideTests
    rw [h2, Real.norm_eq_abs, Finset.abs_prod, ← Finset.mul_prod_erase _ _ hi]
    exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => unitTest_abs_le (hq i) _)

/-- For fixed displacements `y` of the other edges the form is `η₁[q',q]` (lines 3604–3606). -/
private theorem integral_firstEdge {I : Finset (Fin m)} (hI : I.Nonempty) (η : SignedMeasure Space) {a : Fin m → Space} {q : Fin m → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) (y : Fin m → Space) :
    ∫ᵛ x, tupleInt q (x + y) ∂•(η.map (edgeShift I)) = configForm (η.map displacementConfig) (sideTests I q y) := by
  have := isFiniteMeasure_variation η
  obtain ⟨j, hj⟩ := hI
  have ht := isTuple_unitTest hq j
  have hs := isTuple_sideTests ⟨j, hj⟩ hq y
  have c1 : Continuous fun x => tupleInt q (x + y) := ht.continuous_tupleInt.comp (by fun_prop)
  have i1 : Integrable ((fun x => tupleInt q (x + y)) ∘ edgeShift I) η.variation :=
    Integrable.of_bound (c1.measurable.comp (measurable_edgeShift I)).aestronglyMeasurable _ (Filter.Eventually.of_forall fun v => ht.abs_tupleInt_le _)
  have i2 : Integrable (tupleInt (sideTests I q y) ∘ displacementConfig) η.variation :=
    Integrable.of_bound (hs.continuous_tupleInt.measurable.comp measurable_displacementConfig).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun v => hs.abs_tupleInt_le _)
  rw [configForm_eq, VectorMeasure.integral_map (measurable_edgeShift I) c1.aestronglyMeasurable i1,
    VectorMeasure.integral_map measurable_displacementConfig hs.continuous_tupleInt.aestronglyMeasurable i2]
  congr 1
  funext v
  unfold tupleInt sideTests
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [prod_side I fun k i => q i (z + displacementConfig v k + y i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I <;> simp [hi, edgeShift, displacementConfig, add_assoc]

/-- The localisation of `η₁` for fixed displacements of the other edges (line 3608). -/
private theorem firstEdge_le {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) {I : Finset (Fin m)} (hI : I.Nonempty) (ν : SignedMeasure (Fin 2 → Space))
    {a : Fin m → Space} {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) (y : Fin m → Space) :
    ‖configForm ν (sideTests I q y)‖ₑ ≤ ∫⁻ b, ENNReal.ofReal (4 * P) ^ 2 * ENNReal.ofReal 36 ^ m * (near (treePoints I b y) a * testSup ν b) := by
  refine (localize ν hψ (isTuple_sideTests hI hq y) (w := fun k b => 4 * (∏ i ∈ side I k, 36 * nearOne (a i) (b + y i)) * P)
    fun k => isLoc_prod hψ (side I k) hq).trans_eq (lintegral_congr fun b => ?_)
  have hn (u v : Space) : 0 ≤ 36 * nearOne u v := by unfold nearOne; split_ifs <;> norm_num
  have h1 (k : Fin 2) : ENNReal.ofReal (4 * (∏ i ∈ side I k, 36 * nearOne (a i) (b k + y i)) * P) =
      ENNReal.ofReal (4 * P) * ∏ i ∈ side I k, ENNReal.ofReal (36 * nearOne (a i) (b k + y i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => hn _ _, ← ENNReal.ofReal_mul (by have := hψ.pos; positivity)]
    congr 1
    ring
  simp only [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod_side I fun k i => ENNReal.ofReal (36 * nearOne (a i) (b k + y i))]
  have h2 := prod_nearOne 36 (treePoints I b y) a
  unfold treePoints at h2 ⊢
  rw [h2]
  ring

/-- The change of the weight (line 3610). -/
private theorem exists_weight_tree : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (m : ℕ) (I : Finset (Fin m)) (b : Fin 2 → Space) (y a : Fin m → Space),
    (∀ i, ‖treePoints I b y i - a i‖ ≤ 2) → weight a ≤ D * (weight b * shiftWeight y) := by
  obtain ⟨D, hD, h⟩ := exists_weight_near
  obtain ⟨D', hD', h'⟩ := exists_weight_le 2 (by norm_num)
  refine ⟨D * D', ENNReal.mul_ne_top hD hD', fun m I b y a ha => (h m _ a ha).trans ?_⟩
  rw [mul_assoc]
  gcongr
  have hb := configDiam_nonneg b
  have hy := norm_nonneg y
  rw [weight_eq b, shiftWeight_eq, ← ENNReal.ofReal_mul (pow_nonneg (by linarith only [hb]) _), ← mul_pow]
  refine h' m _ _ ?_
  have h1 : configDiam (treePoints I b y) ≤ configDiam b + 2 * ‖y‖ := by
    refine configDiam_le (by linarith only [hb, hy]) fun i k => ?_
    have h2 : treePoints I b y i - treePoints I b y k = (b (if i ∈ I then 1 else 0) - b (if k ∈ I then 1 else 0)) + (y i - y k) := by
      unfold treePoints
      abel
    rw [h2]
    have h3 := norm_add_le (b (if i ∈ I then 1 else 0) - b (if k ∈ I then 1 else 0)) (y i - y k)
    linarith only [h3, dist_le_configDiam b (if i ∈ I then 1 else 0) (if k ∈ I then 1 else 0), norm_sub_le (y i) (y k), norm_le_pi_norm y i, norm_le_pi_norm y k]
  have h4 := mul_nonneg hb hy
  linarith only [h1, h4, hb]

/-- The norm of the convolution of the law of the first edge with a law `ρ` of displacements. -/
private theorem exists_conv_le (m : ℕ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ I : Finset (Fin m), I.Nonempty → ∀ (η : SignedMeasure Space) (ρ : SignedMeasure (Fin m → Space)),
    configNorm (signedConv (η.map (edgeShift I)) ρ) ≤ D * (displacementNorm η * ∫⁻ y, shiftWeight y ∂ρ.variation) := by
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  obtain ⟨D, hD, hweight⟩ := exists_weight_tree
  let E : ℝ≥0∞ := ENNReal.ofReal (4 * P) ^ 2 * ENNReal.ofReal 36 ^ m
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  refine ⟨E * (D * ballVol ^ m), ENNReal.mul_ne_top hE (ENNReal.mul_ne_top hD (ENNReal.pow_ne_top ballVol_ne_top)), fun I hI η ρ => ?_⟩
  obtain ⟨j, hj⟩ := id hI
  have hm : 1 ≤ m := by have := j.isLt; omega
  have := isFiniteMeasure_variation ρ
  have := sigmaFinite_pinnedVolume m
  have := sigmaFinite_pinnedVolume 2
  set ν : SignedMeasure (Fin 2 → Space) := η.map displacementConfig with hν
  have hS := measurable_testSup (by norm_num) ν
  have hnear : Measurable fun p : ((Fin m → Space) × (Fin 2 → Space)) × (Fin m → Space) => near (treePoints I p.1.2 p.2) p.1.1 :=
    measurable_near.comp (((measurable_treePoints I).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk (measurable_fst.comp measurable_fst))
  have hN : Measurable fun p : (Fin m → Space) × (Fin 2 → Space) => ∫⁻ y, near (treePoints I p.2 y) p.1 ∂ρ.variation := hnear.lintegral_prod_right'
  have hinv (b : Fin 2 → Space) (y a : Fin m → Space) (x : Space) : near (treePoints I (fun i => b i + x) y) (fun i => a i + x) = near (treePoints I b y) a := by
    rw [← near_add _ a x]
    congr 1
    funext i
    unfold treePoints
    exact add_right_comm _ _ _
  let H : (Fin m → Space) → (Fin 2 → Space) → ℝ≥0∞ := fun a b => (∫⁻ y, near (treePoints I b y) a ∂ρ.variation) * testSup ν b
  have hH : Measurable fun p : (Fin m → Space) × (Fin 2 → Space) => H p.1 p.2 := hN.mul (hS.comp measurable_snd)
  have hHa (a : Fin m → Space) : Measurable fun b => H a b := hH.comp (measurable_prodMk_left (x := a))
  have hHinv (a : Fin m → Space) (b : Fin 2 → Space) (x : Space) : H (fun i => a i + x) (fun i => b i + x) = H a b := by
    simp only [H, hinv, testSup_add]
  let K : (Fin m → Space) → ℝ≥0∞ := fun a => E * ∫⁻ b, H a b
  have hKinv (a : Fin m → Space) (x : Space) : K (fun i => a i + x) = K a := by
    simp only [K]
    congr 1
    rw [← lintegral_add_right_eq_self _ fun _ => x]
    exact lintegral_congr fun b => hHinv a b x
  have hK : ∀ a, testSup (signedConv (η.map (edgeShift I)) ρ) a ≤ K a := by
    refine testSup_le hKinv fun a q hq => ?_
    have ht := isTuple_unitTest hq j
    rw [configForm_eq]
    refine (enorm_integral_conv_le _ ρ ht.continuous_tupleInt.measurable ht.abs_tupleInt_le).trans ?_
    simp only [integral_firstEdge hI η hq]
    refine (lintegral_mono fun y => firstEdge_le hψ hI _ hq y).trans_eq ?_
    have hn1 : Measurable fun p : (Fin m → Space) × (Fin 2 → Space) => near (treePoints I p.2 p.1) a :=
      hnear.comp (f := fun p : (Fin m → Space) × (Fin 2 → Space) => ((a, p.2), p.1)) (by fun_prop)
    have hn2 : Measurable fun p : (Fin m → Space) × (Fin 2 → Space) => near (treePoints I p.2 p.1) a * testSup ν p.2 := hn1.mul (hS.comp measurable_snd)
    rw [lintegral_lintegral_swap (hn2.const_mul _).aemeasurable]
    dsimp only [K]
    rw [← lintegral_const_mul _ (hHa a)]
    refine lintegral_congr fun b => ?_
    dsimp only [H]
    have hn3 : Measurable fun y => near (treePoints I b y) a := hn1.comp (measurable_prodMk_right (y := b))
    rw [lintegral_const_mul _ (hn3.mul_const _), lintegral_mul_const _ hn3]
  have hWH : Measurable fun p : (Fin m → Space) × (Fin 2 → Space) => weight p.1 * H p.1 p.2 := (measurable_weight.comp measurable_fst).mul hH
  have hws : Measurable fun b => weight b * testSup ν b := measurable_weight.mul hS
  have hint (b : Fin 2 → Space) : ∫⁻ a, weight a * H a b ≤ D * ballVol ^ m * (∫⁻ y, shiftWeight y ∂ρ.variation) * (weight b * testSup ν b) := by
    have hn4 : Measurable fun p : (Fin m → Space) × (Fin m → Space) => near (treePoints I b p.2) p.1 :=
      hnear.comp (f := fun p : (Fin m → Space) × (Fin m → Space) => ((p.1, b), p.2)) (by fun_prop)
    have hn5 : Measurable fun p : (Fin m → Space) × (Fin m → Space) => weight p.1 * near (treePoints I b p.2) p.1 := (measurable_weight.comp measurable_fst).mul hn4
    have h1 (a : Fin m → Space) : weight a * H a b = (∫⁻ y, weight a * near (treePoints I b y) a ∂ρ.variation) * testSup ν b := by
      have hn6 : Measurable fun y => near (treePoints I b y) a := hn4.comp (measurable_prodMk_left (x := a))
      rw [lintegral_const_mul _ hn6, mul_assoc]
    simp only [h1]
    rw [lintegral_mul_const _ hn5.lintegral_prod_right', lintegral_lintegral_swap hn5.aemeasurable]
    calc _ ≤ (∫⁻ y, D * weight b * ballVol ^ m * shiftWeight y ∂ρ.variation) * testSup ν b := by
          gcongr with y
          refine (lintegral_weight_near_le (treePoints I b y) fun a h => hweight m I b y a h).trans_eq ?_
          ring
      _ = _ := by
          rw [lintegral_const_mul _ measurable_shiftWeight]
          ring
  calc configNorm (signedConv (η.map (edgeShift I)) ρ) ≤ ∫⁻ a, E * (∫⁻ b, weight a * H a b) ∂pinnedVolume m := by
        rw [configNorm_eq]
        refine lintegral_mono fun a => (mul_le_mul_right (hK a) _).trans_eq ?_
        rw [lintegral_const_mul _ (hHa a)]
        exact mul_left_comm _ _ _
    _ = E * ∫⁻ b, (∫⁻ a, weight a * H a b) ∂pinnedVolume 2 := by
        rw [lintegral_const_mul _ hWH.lintegral_prod_right']
        congr 1
        exact transport hm (by norm_num) hWH fun a b c => by rw [weight_add, hHinv]
    _ ≤ E * ∫⁻ b, D * ballVol ^ m * (∫⁻ y, shiftWeight y ∂ρ.variation) * (weight b * testSup ν b) ∂pinnedVolume 2 := by
        gcongr with b
        exact hint b
    _ = E * (D * ballVol ^ m) * (displacementNorm η * ∫⁻ y, shiftWeight y ∂ρ.variation) := by
        rw [lintegral_const_mul _ hws, ← configNorm_eq, displacementNorm, ← hν]
        ring

/-- **Lemma 10.6 (ii)** (line 3572). -/
public theorem kernelCalculusTree : KernelCalculus.partTree.Stmt := by
  intro m n
  obtain ⟨D, hD, h⟩ := exists_conv_le m
  refine ⟨D.toReal, fun I hI _ η => ?_⟩
  rw [ofReal_toReal_mul hD, treeMeasure_succ]
  refine (h (I 0) hI (η 0) _).trans ?_
  gcongr
  exact lintegral_shiftWeight_tree_le _ _

end Phi44Eps.Proofs
