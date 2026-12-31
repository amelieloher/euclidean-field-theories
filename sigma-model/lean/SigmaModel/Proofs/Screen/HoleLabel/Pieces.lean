module

public import SigmaModel.Proofs.Screen.HoleLabel.Energy
public import SigmaModel.Proofs.Screen.HoleLabel.BoxData
public import SigmaModel.Proofs.Screen.HoleLabel.Scales
public import SigmaModel.Statements.Screen.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three source estimates for ScreenHoleLabelEnergy

L5875 uses the ball estimate on the top tiles. L5875–L5880 bound a lower level
by its global label energy. L5881–L5885 use the extra slow-site multiplier.
-/

public section

open MeasureTheory
open scoped ENat ENNReal

namespace SigmaModel.ScreenHoleLabelEnergy

open FormCalc Bg

variable {t w n : ℕ}

/-- Smooth potential and bounds for a single fixed trace weight. -/
structure WeightData (β : ℝ) (X P : Finset (Site t w))
    (W : Config (Site t w) n → ℝ) (f : (X → Amb n) → ℝ) : Prop where
  potential : ContDiff ℝ (↑(⊤ : ℕ∞)) f
  local_potential : ∀ u v, (∀ x : X, x.val ∈ P → u x = v x) → f u = f v
  rotation : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ u, f (fun x => g (u x)) = f u
  identity : ∀ η : Config (Site t w) n, W η = Real.exp (-f (fun x : X => (η x : Amb n)))
  bounds : ∀ η, 0 ≤ W η ∧ W η ≤ β

theorem WeightData.continuous {β : ℝ} {X P : Finset (Site t w)}
    {W : Config (Site t w) n → ℝ} {f : (X → Amb n) → ℝ} (h : WeightData β X P W f) :
    Continuous W := by
  rw [show W = _ from funext h.identity]
  exact Real.continuous_exp.comp
    (h.potential.continuous.comp (continuous_pi fun x : X =>
      continuous_subtype_val.comp (continuous_apply x.val))).neg

theorem WeightData.local_weight {β : ℝ} {X P : Finset (Site t w)}
    {W : Config (Site t w) n → ℝ} {f : (X → Amb n) → ℝ} (h : WeightData β X P W f)
    {η η' : Config (Site t w) n} (he : Set.EqOn η η' P) : W η = W η' := by
  rw [h.identity, h.identity, h.local_potential _ _ (fun x hx => congrArg Subtype.val (he hx))]

theorem WeightData.on_glue {β : ℝ} {X P : Finset (Site t w)}
    {W : Config (Site t w) n → ℝ} {f : (X → Amb n) → ℝ} (h : WeightData β X P W f)
    (η : Config (Site t w) n) (q : Config X n) :
    W (glue X q η) = Real.exp (-f (ambient q)) := by
  rw [h.identity]
  congr 2
  apply congrArg f
  funext x
  simp [glue, ambient, x.property]

/-- The observed labels are the ball sites at which the speed is the top speed. -/
@[expose] noncomputable def observed (X : Finset (Site t w)) (y : Site t w) (r h : ℝ)
    (s : Site t w → ℝ) : Finset X :=
  open Classical in
  Finset.univ.filter fun x : X => x.val ∈ screenBall X y r ∧ s x = h

/-- View a source region as labels of the ambient box. -/
@[expose] noncomputable def source (X D : Finset (Site t w)) : Finset X :=
  open Classical in
  Finset.univ.filter fun x : X => x.val ∈ D

theorem source_mem (X D : Finset (Site t w)) (x : X) : x ∈ source X D ↔ x.val ∈ D := by
  classical
  simp [source]

theorem top_bound (hFibre : FibreLabelsMeasurable.Stmt)
    {C K β : ℝ} (hn : 3 ≤ n) (hβ : 0 < β) {h : ℕ} {r : ℝ}
    (X P Q : Finset (Site t w)) (y : Site t w) (s : Site t w → ℝ)
    (A : Fin n × Fin n)
    (W : Config (Site t w) n → ℝ) (f : (X → Amb n) → ℝ) (hf : WeightData β X P W f)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (H : let V := fun (Q' : Finset (Site t w)) (η : Config (Site t w) n) =>
          screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
            (source X (Q'.biUnion fun a => square a h)) (planeGen A.1 A.2)
        (h : ℝ) ^ 2 * (∫ η, ∑ x : X, if (x : Site t w) ∈ screenBall X y r
            then labelCost (fun x : X => s x / √β) (V Q η) x else 0 ∂μ) ≤ C * K * r ^ 2) :
    let ν := fun η => screenWeightedLaw β X η W
    let V := fun η => screenRotation (ν η) β (fun x : X => s x)
      (source X (Q.biUnion fun a => square a h)) (planeGen A.1 A.2)
    (∫ η, screenLabelEnergy β (fun x : X => s x) (V η) (observed X y r h s) ∂μ) ≤
      C * K * r ^ 2 := by
  classical
  intro ν V
  let D := observed X y r h s
  let sp := fun x : X => s x / √β
  let E := Finset.univ.filter fun x : X => x.val ∈ screenBall X y r
  obtain ⟨hi, _, hx⟩ := fibre_integrable (β := β) hFibre (by omega) X W hf.continuous.measurable
    (fun q => (hf.bounds q).2) hβ.le (fun x : X => s x) D
    (source X (Q.biUnion fun a => square a h)) _ (plane_skew A) μ
  have hp (η : Config (Site t w) n) :
      screenLabelEnergy β (fun x : X => s x) (V η) D ≤
        (h : ℝ) ^ 2 * ∑ x ∈ E, labelCost sp (V η) x := by
    unfold screenLabelEnergy
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl (fun x hx => ?_)).le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (s := D) (t := E)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
        fun x _ _ => mul_nonneg (sq_nonneg _) (label_nonneg sp (V η) x))
    have he : s x = h := (Finset.mem_filter.mp hx).2.2
    change s x ^ 2 * labelCost sp (V η) x = (h : ℝ) ^ 2 * labelCost sp (V η) x
    rw [he]
  have hsum := (integrable_finsetSum E (fun x _ => hx x)).const_mul ((h : ℝ) ^ 2)
  have hh := integral_mono hi hsum hp
  rw [integral_const_mul] at hh
  exact hh.trans (by simpa only [E, Finset.sum_filter] using H)

/-- The retained-level inequality L5831 followed by integration. -/
theorem low_bound (hFibre : FibreLabelsMeasurable.Stmt)
    (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (C : ℝ)
    (hC : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (β : ℝ)
      (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι)
      (s : ι → ℝ), IsScoreData β c g K P (fun _ => 0) s →
      (∀ x, ∑ y, c x y ≤ 4) → (∀ x y, c x y ≠ 0 → |s x - s y| ≤ 1 / 100) →
      (∀ x ∈ P, ∀ y ∈ P, s x = s y) →
      ∀ (a : Fin n × Fin n) (D : Finset ι) (m : ℝ), a ∈ planes n → 0 < m →
      (∀ x ∈ D, s x ≤ m ∧ ∀ y, c x y ≠ 0 → s y ≤ m) →
      let V := screenRotation (scoreLaw β c g K) β s D (planeGen a.1 a.2)
      screenLabelEnergy β s V Finset.univ ≤ C * m ^ 2 * minCost (fun x => s x / √β) V)
    (X P U : Finset (Site t w)) (s : Site t w → ℝ) (hs : ∀ x, 0 < s x)
    (hlip : ∀ x y, siteDist x y ≤ 1 → |s x - s y| ≤ 1 / 100)
    (hP : ∀ x ∈ P, ∀ y ∈ P, s x = s y)
    {m : ℝ} (hm : 0 < m) (hU : ∀ x ∈ U, ∀ y, siteDist x y ≤ 1 → s y ≤ m)
    (A : Fin n × Fin n) (hA : A ∈ planes n) (D : Finset X)
    (W : Config (Site t w) n → ℝ) (f : (X → Amb n) → ℝ) (hf : WeightData β X P W f)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] :
    let ν := fun η => screenWeightedLaw β X η W
    let V := fun η => screenRotation (ν η) β (fun x : X => s x) (source X U) (planeGen A.1 A.2)
    (∫ η, screenLabelEnergy β (fun x : X => s x) (V η) D ∂μ) ≤
      C * m ^ 2 * (∫ η, minCost (fun x : X => s x / √β) (V η) ∂μ) := by
  classical
  intro ν V
  obtain ⟨hi, hj, _⟩ := fibre_integrable (β := β) hFibre (by omega) X W hf.continuous.measurable
    (fun q => (hf.bounds q).2) hβ.le (fun x : X => s x) D (source X U) _ (plane_skew A) μ
  rw [← integral_const_mul]
  refine integral_mono hi (hj.const_mul _) fun η => ?_
  obtain ⟨d, he⟩ := weightedLaw_scoreLaw (β := β) (by omega) X η W f hf.potential.continuous
    (hf.on_glue η)
  have hd := box_score_data hβ X P η s hs f hf.potential hf.local_potential hf.rotation d
  have h := hC X β _ _ _ _ _ hd (bond_row X) (fun x y hc => hlip x y (bond_dist hc))
    (fun x hx y hy => hP x hx y hy) A (source X U) m hA hm (fun x hx =>
      ⟨hU x ((source_mem X U x).mp hx) x (by simp [siteDist]),
        fun y hxy => hU x ((source_mem X U x).mp hx) y (bond_dist hxy)⟩)
  refine (energy_mono _ _ _ (Finset.subset_univ D)).trans ?_
  let P (ω : Measure (Config X n)) : Prop :=
    let Z := screenRotation ω β (fun x : X => s x) (source X U) (planeGen A.1 A.2)
    screenLabelEnergy β (fun x : X => s x) Z Finset.univ ≤
      C * m ^ 2 * minCost (fun x : X => s x / √β) Z
  change P (screenWeightedLaw β X η W)
  rw [congrArg P he]
  exact h


theorem trace_mean (hTrace : TraceRatioBounds.Stmt) (hn : 3 ≤ n)
    {β : ℝ} (hβ : 0 < β) {L J j : ℕ} {B : ℕ → ℝ} (hL : 2 ≤ L) (hj : j ≤ J)
    (hBj : 1 ≤ B j) (X : Finset (Site t w)) (b : Site t w) (hb : square b (L ^ j) ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hT : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    (∫ q, traceWeight L j β (B j) b q ∂μ) ≤
      (screenTraceBound L (L ^ J) J β B X μ).toReal *
        screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) := by
  let W := traceWeight (n := n) L j β (B j) b
  let T := screenTraceBound L (L ^ J) J β B X μ
  let d := screenLog (L ^ J : ℕ) ((L : ℝ) ^ j)
  have hd : 0 < d := zero_lt_one.trans_le (log_pos ..)
  have hT₁ : (1 : ℝ) ≤ T.toReal := by
    simpa using ENNReal.toReal_mono hT.ne (le_sup_left : 1 ≤ T)
  obtain ⟨hm, hM⟩ := trace_moment hTrace hn hβ hL hj hBj X b hb μ hT
  have h' : Integrable (fun q => (W q ^ 2 / d + d) / 2) μ :=
    ((hm.integrable_sq.div_const d).add (integrable_const d)).div_const 2
  have he (q : Config (Site t w) n) : W q ≤ (W q ^ 2 / d + d) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have h := sq_nonneg (W q - d)
    have h₁ : 2 * W q - d ≤ W q ^ 2 / d := (le_div_iff₀ hd).2 (by nlinarith)
    linarith
  refine (integral_mono (hm.integrable (by norm_num)) h' he).trans ?_
  rw [integral_div, integral_add (hm.integrable_sq.div_const d) (integrable_const d),
    integral_div, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hi : (∫ q, W q ^ 2 ∂μ) / d ≤ T.toReal * d := (div_le_iff₀ hd).2 (by
    simpa only [pow_two, mul_assoc] using hM)
  linarith [mul_le_mul_of_nonneg_right hT₁ hd.le]

/-- At a full-speed observed label, the slow-site multiplier dominates h times the weight. -/
theorem slow_multiplier {ι : Type} [Fintype ι] {β h : ℝ} (hh : 1 ≤ h)
    {ν : Measure (Config ι n)} (s : ι → ℝ) (V : FormSp ℝ ν 1) (D : Finset ι)
    (hD : ∀ x ∈ D, s x = h) :
    h * screenLabelEnergy β s V D ≤
      ∑ x, (s x * (1 + s x)) ^ 2 * labelCost (fun x => s x / √β) V x := by
  unfold screenLabelEnergy
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun x hx => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      mul_nonneg (sq_nonneg _) (label_nonneg _ _ x))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (label_nonneg _ _ x)
  rw [hD x hx, mul_pow]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h] : h ≤ (1 + h) ^ 2) (sq_nonneg h)

/-- Slow sites contribute through the mass of the unnormalised law. -/
theorem slow_bound {β h Cs : ℝ} (hn : 3 ≤ n) (hβ : 0 < β) (hh : 1 ≤ h)
    (hSmall : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (β : ℝ)
      (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι)
      (s : ι → ℝ), IsScoreData β c g K P (fun _ => 0) s →
      (∀ x, ∑ y, c x y ≤ 4 ∧ ‖g x‖ ≤ 4) →
      (∀ x y, c x y ≠ 0 → |s x - s y| ≤ 1 / 100) →
      (∀ x ∈ P, s x < 1 ∧ ∀ y ∈ P, s y = s x) →
      ∀ a ∈ planes n,
        let D := Finset.univ.filter fun x => s x < 1
        let ν := scoreLaw β c g K
        let V := screenRotation ν β s D (planeGen a.1 a.2)
        (∑ x, (s x * (1 + s x)) ^ 2 * labelCost (fun y => s y / √β) V x) ≤
          Cs * β * D.card * (ν Set.univ).toReal)
    (hFibre : FibreLabelsMeasurable.Stmt)
    (X P : Finset (Site t w)) (s : Site t w → ℝ) (hs : ∀ x, 0 < s x)
    (hlip : ∀ x y, siteDist x y ≤ 1 → |s x - s y| ≤ 1 / 100)
    (hP : ∀ x ∈ P, s x < 1 ∧ ∀ y ∈ P, s y = s x)
    (A : Fin n × Fin n) (hA : A ∈ planes n) (D : Finset X) (hD : ∀ x ∈ D, s x = h)
    (W : Config (Site t w) n → ℝ) (f : (X → Amb n) → ℝ) (hf : WeightData β X P W f)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) :
    let ν := fun η => screenWeightedLaw β X η W
    let U := source X (screenSlowSites X s)
    let V := fun η => screenRotation (ν η) β (fun x : X => s x) U (planeGen A.1 A.2)
    h * (∫ η, screenLabelEnergy β (fun x : X => s x) (V η) D ∂μ) ≤
      Cs * β * U.card * (∫ q, W q ∂μ) := by
  classical
  intro ν U V
  obtain ⟨hi, _, _⟩ := fibre_integrable (β := β) hFibre (by omega) X W hf.continuous.measurable
    (fun q => (hf.bounds q).2) hβ.le (fun x : X => s x) D U _ (plane_skew A) μ
  obtain ⟨hi', he⟩ := weighted_mass (by omega) X W hf.continuous.measurable
    (fun q => (hf.bounds q).1) (fun q => (hf.bounds q).2) μ hμ
  rw [← he, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hi.const_mul _) (hi'.const_mul _) fun η => ?_
  obtain ⟨d, hν⟩ := weightedLaw_scoreLaw (β := β) (by omega) X η W f hf.potential.continuous
    (hf.on_glue η)
  have hd := box_score_data hβ X P η s hs f hf.potential hf.local_potential hf.rotation d
  have h := hSmall X β _ _ _ _ _ hd (fun x => ⟨bond_row X x, exterior_norm X η x⟩)
    (fun x y hc => hlip x y (bond_dist hc)) (fun x hx => ⟨(hP x hx).1,
      fun y hy => (hP x hx).2 y hy⟩) A hA
  have hU : U = Finset.univ.filter (fun x : X => s x < 1) := by
    ext x
    simp [U, source, screenSlowSites]
  let P (ω : Measure (Config X n)) : Prop :=
    let Z := screenRotation ω β (fun x : X => s x) U (planeGen A.1 A.2)
    (∑ x : X, (s x * (1 + s x)) ^ 2 * labelCost (fun y : X => s y / √β) Z x) ≤
      Cs * β * U.card * (ω Set.univ).toReal
  have hp : P (scoreLaw β (bondCount (Subtype.val : X → Site t w))
      (exteriorField X η) (fun u => d + f u)) := by
    simpa only [P, hU] using h
  refine (slow_multiplier hh (fun x : X => s x) (V η) D hD).trans ?_
  change P (screenWeightedLaw β X η W)
  rwa [congrArg P hν]

end SigmaModel.ScreenHoleLabelEnergy
