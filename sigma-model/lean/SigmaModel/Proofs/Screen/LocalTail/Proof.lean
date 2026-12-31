module

public import SigmaModel.Statements.Screen.Local
public import SigmaModel.Proofs.Screen.LocalTail.Source
public import SigmaModel.Proofs.Screen.LocalTail.Pair
public import SigmaModel.Proofs.Screen.LocalTail.Localise

/-!
# ScreenLocalTail
Exponential localization of the minimum pair, L5773–L5776 and L5785–L5797.
-/

public section

open MeasureTheory
open scoped ENat InnerProductSpace

namespace SigmaModel.ScreenLocalTail

open FormCalc Bg

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem class_zero_on_labels {ν : Measure (Config ι n)} {p : ℕ}
    {W : Config ι n → Idx ι n p → ℝ} {Z : FormSp ℝ ν p} (hZ : IsClass Z W)
    (Φ : (Fin p → ι) → ℝ) (hW : ∀ q I, Φ (labels I) ≠ 0 → W q I = 0) :
    ∀ᵐ q ∂ν, ∀ I : Idx ι n p, Φ (labels I) ≠ 0 → Z.val q I = 0 := by
  filter_upwards [hZ] with q hq I hI
  rw [show Z.val q = arr (W q) from hq]
  change _ * W q I = 0
  rw [hW q I hI, mul_zero]

private noncomputable def tail {ν : Measure (Config ι n)} {p : ℕ} (ρ : ι → ℝ)
    (V : FormSp ℝ ν (p + 1)) (a : ℝ) : ℝ :=
  open Classical in ∑ x, if a ≤ ρ x then siteEnergy V x else 0

private theorem tail_nonneg {ν : Measure (Config ι n)} {p : ℕ} (ρ : ι → ℝ)
    (V : FormSp ℝ ν (p + 1)) (a : ℝ) : 0 ≤ tail ρ V a := by
  classical
  apply Finset.sum_nonneg
  intro x _
  split <;> simp [siteEnergy_nonneg]

private theorem tail_antitone {ν : Measure (Config ι n)} {p : ℕ} (ρ : ι → ℝ)
    (V : FormSp ℝ ν (p + 1)) : Antitone (tail ρ V) := by
  classical
  intro a b hab
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : b ≤ ρ x
  · rw [ite_eq_left hx, ite_eq_left (hab.trans hx)]
  · rw [ite_eq_right hx]
    split <;> simp [siteEnergy_nonneg]

private theorem tail_at_zero {ν : Measure (Config ι n)} {p : ℕ} (ρ : ι → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (V : FormSp ℝ ν (p + 1)) : tail ρ V 0 = ‖V‖ ^ 2 := by
  classical
  simp only [tail, ite_eq_left (hρ _), sum_siteEnergy]

private theorem pair_tail_step (hLoc : LocalisationPair.Stmt)
    (hn : 2 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 1 ≤ h)
    (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι)
    (hc : ∀ x y, c x y = c y x) (hc₀ : ∀ x y, 0 ≤ c x y)
    (hrow : ∀ x, ∑ y, c x y ≤ 4) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hP : ∀ u v, Set.EqOn u v P → K u = K v)
    (s ρ : ι → ℝ) (hs : ∀ x, 0 < s x ∧ s x ≤ h)
    (hρP : ∀ x ∈ P, ∀ y ∈ P, ρ x = ρ y)
    (hρc : ∀ x y, c x y ≠ 0 → |ρ x - ρ y| ≤ 1) :
    let ν := expLaw fun u => pairPotential β c g u + K u
    let w := fun x => s x / √β
    ∀ (Y : FormSp ℝ ν 1) (T : FormSp ℝ ν 2) (B : FormSp ℝ ν 0) (F : FormSp ℝ ν 1),
      GraphAdjoint (extGraph ℝ ν w 0) Y B → WithLp.toLp 2 (Y, T) ∈ extGraph ℝ ν w 1 →
      GraphAdjoint (extGraph ℝ ν w 1) T F → WithLp.toLp 2 (T, 0) ∈ extGraph ℝ ν w 2 →
      ∀ a ≥ 0,
        let φ := fun x => layerCutoff a h (ρ x)
        (∀ Y' b d, IsLabelMul (fun l => cutoffOne φ l ^ 2) Y Y' →
          GraphAdjoint (extGraph ℝ ν w 0) Y' b → WithLp.toLp 2 (Y', d) ∈ extGraph ℝ ν w 1 →
          ⟪Y', Y⟫_ℝ + (⟪b, B⟫_ℝ + ⟪d, T⟫_ℝ) = 0) →
        (∀ T' z, IsLabelMul (fun l => cutoffTwo φ l ^ 2) T T' →
          GraphAdjoint (extGraph ℝ ν w 1) T' z → ⟪T', T⟫_ℝ + ⟪z, F⟫_ℝ = 0) →
        tail ρ Y (a + 5 * h) + tail ρ T (a + 5 * h) ≤ (tail ρ Y a + tail ρ T a) / 2 := by
  classical
  intro ν w Y T B F hYδ hYd hTδ hTd a _ φ hY hT
  have hw (x) : w x ≠ 0 := div_ne_zero (hs x).1.ne' (Real.sqrt_pos.2 hβ).ne'
  have hφP (x) (hx : x ∈ P) (y) (hy : y ∈ P) : φ x = φ y := by
    dsimp only [φ]
    rw [hρP x hx y hy]
  obtain ⟨Y₁, hY₁, hnormY⟩ := localised_norm_le hLoc (p := 0) hn β c g K P hc hK hP w hw
    (cutoffOne φ) (cutoffOne_symm φ) (fun x hx y hy l => by
      rw [cutoffOne_diff, hφP x hx y hy, sub_self]) Y B T hYδ hYd hY
  obtain ⟨T₁, hT₁, hnormT⟩ := localised_norm_le hLoc (p := 1) hn β c g K P hc hK hP w hw
    (cutoffTwo φ) (cutoffTwo_symm φ) (fun x hx y hy l => by
      rw [cutoffTwo_diff, hφP x hx y hy, sub_self]) T F 0 hTδ hTd (by
        intro T' z d hm hz _
        rw [inner_zero_right, add_zero]
        exact hT T' z hm hz)
  have hYtail := cutoff_tail_bound ρ a h hh Y Y₁ (cutoffOne φ) (fun _ _ => le_rfl) hY₁
  have hTtail := cutoff_tail_bound ρ a h hh T T₁ (cutoffTwo φ) (fun x l =>
    show φ x ≤ max (φ x) (φ (l 0)) from le_max_left _ _) hT₁
  have hedge (x y : ι) (hcxy : c x y ≠ 0) (hne : φ x ≠ φ y) :
      a ≤ ρ x ∧ a ≤ ρ y ∧ |φ x - φ y| ≤ 1 / (4 * h) :=
    ⟨(layerCutoff_bond_active (hρc x y hcxy) hne).1,
      (layerCutoff_bond_active (hρc x y hcxy) hne).2, layerCutoff_bond hh (hρc x y hcxy)⟩
  have hErrY := cutoffError_layer Y (cutoffOne φ) β h c s (fun x => a ≤ ρ x)
    hβ hh hc₀ hc hrow (fun x => ⟨(hs x).1.le, (hs x).2⟩) (by
      intro x y l hxy hd
      rw [cutoffOne_diff] at hd ⊢
      exact hedge x y hxy (sub_ne_zero.mp hd))
  have hErrT := cutoffError_layer T (cutoffTwo φ) β h c s (fun x => a ≤ ρ x)
    hβ hh hc₀ hc hrow (fun x => ⟨(hs x).1.le, (hs x).2⟩) (by
      intro x y l hxy hd
      have hne : φ x ≠ φ y := by
        intro he
        apply hd
        rw [cutoffTwo_diff, he, sub_self]
      obtain ⟨hx, hy, hab⟩ := hedge x y hxy hne
      exact ⟨hx, hy, (cutoffTwo_diff_le φ x y l).trans hab⟩)
  change tail ρ Y (a + 5 * h) ≤ ‖Y₁‖ ^ 2 at hYtail
  change tail ρ T (a + 5 * h) ≤ ‖T₁‖ ^ 2 at hTtail
  change cutoffError β c w (cutoffOne φ) Y ≤ ((0 + 1 : ℕ) : ℝ) / 8 * tail ρ Y a at hErrY
  change cutoffError β c w (cutoffTwo φ) T ≤ ((1 + 1 : ℕ) : ℝ) / 8 * tail ρ T a at hErrT
  norm_num only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat] at hErrY hErrT
  have hY' := (hYtail.trans hnormY).trans hErrY
  have hT' := (hTtail.trans hnormT).trans hErrT
  linarith [tail_nonneg ρ T a, tail_nonneg ρ Y a]

private theorem cutoff_one_source_zero {ν : Measure (Config ι n)} (ρ : ι → ℝ)
    {a h : ℝ} (ha : 0 ≤ a) {W : Config ι n → Idx ι n 1 → ℝ}
    {Z Y Y' : FormSp ℝ ν 1} (hZ : IsClass Z W)
    (hW : ∀ q I, 1 < ρ (I 0).1 → W q I = 0)
    (hm : IsLabelMul (fun l => cutoffOne (fun x => layerCutoff a h (ρ x)) l ^ 2) Y Y') :
    ⟪Y', Z⟫_ℝ = 0 := by
  apply inner_zero_of_labels hm
  apply class_zero_on_labels hZ (fun l => cutoffOne (fun x => layerCutoff a h (ρ x)) l ^ 2)
  intro q I hI
  apply hW q I
  by_contra! hn
  apply hI
  change layerCutoff a h (ρ (I 0).1) ^ 2 = 0
  rw [layerCutoff_zero (by linarith : ρ (I 0).1 ≤ a + 1)]
  norm_num

private theorem cutoff_two_source_zero {ν : Measure (Config ι n)} (ρ : ι → ℝ)
    {a h : ℝ} (ha : 0 ≤ a) {W : Config ι n → Idx ι n 2 → ℝ}
    {Z T T' : FormSp ℝ ν 2} (hZ : IsClass Z W)
    (hW : ∀ q I, (∃ k, 1 < ρ (I k).1) → W q I = 0)
    (hm : IsLabelMul (fun l => cutoffTwo (fun x => layerCutoff a h (ρ x)) l ^ 2) T T') :
    ⟪T', Z⟫_ℝ = 0 := by
  apply inner_zero_of_labels hm
  apply class_zero_on_labels hZ (fun l => cutoffTwo (fun x => layerCutoff a h (ρ x)) l ^ 2)
  intro q J hJ
  apply hW q J
  by_contra! hn
  apply hJ
  change (max (layerCutoff a h (ρ (J 0).1)) (layerCutoff a h (ρ (J 1).1))) ^ 2 = 0
  rw [layerCutoff_zero (by linarith [hn 0] : ρ (J 0).1 ≤ a + 1),
    layerCutoff_zero (by linarith [hn 1] : ρ (J 1).1 ≤ a + 1)]
  norm_num

private theorem pair_tail (hLoc : LocalisationPair.Stmt)
    (hn : 2 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 1 ≤ h)
    (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι)
    (hc : ∀ x y, c x y = c y x) (hc₀ : ∀ x y, 0 ≤ c x y)
    (hrow : ∀ x, ∑ y, c x y ≤ 4) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hP : ∀ u v, Set.EqOn u v P → K u = K v)
    (s ρ : ι → ℝ) (hs : ∀ x, 0 < s x ∧ s x ≤ h) (hρ : ∀ x, 0 ≤ ρ x)
    (hρP : ∀ x ∈ P, ∀ y ∈ P, ρ x = ρ y)
    (hρc : ∀ x y, c x y ≠ 0 → |ρ x - ρ y| ≤ 1) :
    let ν := expLaw fun u => pairPotential β c g u + K u
    let w := fun x => s x / √β
    ∀ [IsFiniteMeasure ν] (V : Smooth ℝ ι n 1) (B : Smooth ℝ ι n 0),
      GraphAdjoint (extGraph ℝ ν w 0) (cls ν V.val) (cls ν B.val) →
      (∀ q I, 1 < ρ (I 0).1 → V.val q I = 0) →
      (∀ q I, 1 < ρ (I 0).1 → B.ext w q I = 0) →
      (∀ q J, (∃ k, 1 < ρ (J k).1) → V.ext w q J = 0) →
      ∀ j : ℕ, let U := cls ν V.val
        (∑ x, if (j : ℝ) ≤ ρ x then labelCost w U x else 0) ≤
          2 * Real.exp (-(Real.log 2 / 5) * j / h) * minCost w U := by
  classical
  intro ν w _ V B hδU hu hb ht j U
  let m := minPair (extGraph ℝ ν w 1) U
  obtain ⟨hUc, hTc, hUg⟩ := (SmoothFormClass.proof ℝ ι n 1 V w).2.2 ν
  obtain ⟨_, hBc, hBg⟩ := (SmoothFormClass.proof ℝ ι n 0 B w).2.2 ν
  obtain ⟨hyδ, hyd, htδ, htd, eY, eT⟩ := pair_equations w U (cls ν (B.ext w))
    (cls ν B.val) (cls ν (V.ext w)) hUg hBg hδU
  let A (a : ℝ) := tail ρ m.fst a + tail ρ m.snd a
  have hstep (a : ℝ) (ha : 0 ≤ a) : A (a + 5 * h) ≤ A a / 2 := by
    apply pair_tail_step hLoc hn hβ hh c g K P hc hc₀ hrow hK hP s ρ hs hρP hρc
      m.fst m.snd (cls ν B.val) (U - m.fst) hyδ hyd htδ htd a ha
    · intro Y' b d hm hbb hdd
      rw [eY Y' b d hbb hdd, cutoff_one_source_zero ρ ha hUc hu hm,
        cutoff_one_source_zero ρ ha hBc hb hm, add_zero]
    · intro T' z hm hzz
      rw [eT T' z hzz]
      exact cutoff_two_source_zero ρ ha hTc ht hm
  have hA0 : A 0 = minCost w U := by
    dsimp only [A, minCost]
    rw [tail_at_zero ρ hρ, tail_at_zero ρ hρ, WithLp.prod_norm_sq_eq_of_L2]
  have hAj : A j = ∑ x, if (j : ℝ) ≤ ρ x then labelCost w U x else 0 := by
    dsimp only [A, tail, labelCost]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      by_cases hx : (j : ℝ) ≤ ρ x <;> simp [hx, m]
  rw [← hAj, ← hA0]
  exact tail_iterate (fun _ _ hle => add_le_add (tail_antitone ρ m.fst hle)
    (tail_antitone ρ m.snd hle)) (add_nonneg (tail_nonneg ρ m.fst 0) (tail_nonneg ρ m.snd 0))
      hh hstep j

end SigmaModel.ScreenLocalTail

namespace SigmaModel

open FormCalc Bg ScreenLocalTail

/-- The exponential tail of the weighted minimum pair (L5773–L5776). -/
theorem ScreenLocalTail.proof_of (hLoc : Bg.LocalisationPair.Stmt) : ScreenLocalTail.Stmt := by
  classical
  intro n hn
  refine ⟨Real.log 2 / 5, 2, div_pos (Real.log_pos (by norm_num)) (by norm_num), by norm_num, ?_⟩
  intro t w ht hw β h X P D hβ hh _ _ hPD η K s hdata hs ν w' V hV hlocal j U
  let ρ (x : X) := clippedDistance P D j x
  let c := bondCount (Subtype.val : X → Site t w)
  let S : Set X := {x | (x : Site t w) ∈ D}
  let Q : Set X := {x | (x : Site t w) ∈ P}
  let N : Set X := {x | ρ x ≤ 1}
  have hρS (x : X) (hx : x ∈ S) : ρ x = 0 := clippedDistance_source ht hw P D j hx
  have hρc (x y : X) (hxy : c x y ≠ 0) : |ρ x - ρ y| ≤ 1 :=
    clippedDistance_bond ht hw P D X j x y hxy
  have hSN : S ⊆ N := by
    intro x hx
    change ρ x ≤ 1
    rw [hρS x hx]
    norm_num
  have hN (x : X) (hx : x ∈ S) (y : X) (hxy : c x y ≠ 0) : y ∈ N := by
    have h := (abs_sub_le_iff.mp (hρc x y hxy)).2
    rw [hρS x hx, sub_zero] at h
    exact h
  have hSQ : Disjoint S Q := Set.disjoint_left.mpr fun x hx hy =>
    Finset.disjoint_left.mp hPD hy hx
  obtain ⟨q₀⟩ : Nonempty (Sph n) := by
    let : Nontrivial (Amb n) := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact inferInstance
    exact (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨B, hfinite, hδ, hB, hT⟩ := source_support β c (exteriorField X η) hdata.bond_symm
    K hdata.weight_smooth Q S N hdata.weight_local hSQ hSN hN (fun _ => q₀) w' V
    (fun q I hI => by
      have he : I = fun _ => I 0 := funext fun k => by rw [Subsingleton.elim k 0]
      exact (congrArg (V.val q) he).trans (hV q (I 0).1 (I 0).2 hI)) hlocal
  let : IsFiniteMeasure ν := hfinite
  have htail := pair_tail hLoc (by omega) hβ hh c (exteriorField X η) K Q hdata.bond_symm
    hdata.bond_nonneg bond_sum_le_four hdata.weight_smooth hdata.weight_local s ρ
    (fun x => ⟨hdata.speed_pos x, hs x⟩) (fun x => clippedDistance_nonneg P D j x)
    (fun _ hx _ hy => clippedDistance_const ht hw P D j hx hy) hρc V B hδ
    (fun q I hI => by
      have he : I = fun _ => I 0 := funext fun k => by rw [Subsingleton.elim k 0]
      exact (congrArg (V.val q) he).trans
        (hV q (I 0).1 (I 0).2 (fun hx => by linarith [hρS (I 0).1 hx])))
    (fun q I hI => hB q I (not_le_of_gt hI))
    (fun q J ⟨k, hk⟩ => hT q J ⟨k, fun h => by linarith [hρS (J k).1 h]⟩) j
  simpa only [ρ, clippedDistance_eq_topLayer, w', U, ν, c, scoreLaw] using htail

end SigmaModel
