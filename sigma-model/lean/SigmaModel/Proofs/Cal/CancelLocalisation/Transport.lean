module

public import SigmaModel.Statements.Cal.SmoothingSteps
public import SigmaModel.Proofs.Cal.ResidualAgreement.Stage
import SigmaModel.Proofs.Cal.Support.Step
import SigmaModel.Proofs.Cal.CancelLocalisation.Undo

/-!
# The finer reverse step against the residual field, P2:L4915 (for `CalCancelLocalisation`)

The reverse step is the residual field followed by the history undo. Off a rare set the two
fields agree on a patch, and the chords of the residual field on the patch are small.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Cal

/-- Means of two bounded functions read through a coupling which agrees off a rare set. -/
theorem norm_integral_sub_le_of_coupling {Z Q V : Type*} [MeasurableSpace Z] [MeasurableSpace Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {J : Measure Z} [IsProbabilityMeasure J] {μ : Measure Q}
    {u q : Z → Q} (hu : Measurable u) (hq : Measurable q) (hμ : J.map q = μ)
    {F G : Q → V} (hF : Measurable F) (hG : Measurable G) {a B β : ℝ} (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hβ : 0 ≤ β) (hFb : ∀ᵐ z ∂J, ‖F (u z)‖ ≤ B) (hGb : ∀ w, ‖G w‖ ≤ B)
    {bad : Set Z} (hbad : J bad ≤ ENNReal.ofReal β)
    (hgood : ∀ᵐ z ∂J, z ∉ bad → ‖F (u z) - G (q z)‖ ≤ a) :
    ‖(∫ w, F w ∂J.map u) - ∫ w, G w ∂μ‖ ≤ a + 2*B*β := by
  have hFi : Integrable (fun z => F (u z)) J :=
    Integrable.of_bound (hF.comp hu).aestronglyMeasurable B hFb
  have hGi : Integrable (fun z => G (q z)) J :=
    Integrable.of_bound (hG.comp hq).aestronglyMeasurable B (ae_of_all _ fun z => hGb _)
  rw [← hμ, integral_map hu.aemeasurable hF.aestronglyMeasurable,
    integral_map hq.aemeasurable hG.aestronglyMeasurable, ← integral_sub hFi hGi]
  set T := toMeasurable J bad with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable J bad
  have hind : Integrable (T.indicator fun _ => 2*B) J := (integrable_const _).indicator hTm
  have h : ∀ᵐ z ∂J, ‖F (u z) - G (q z)‖ ≤ a + T.indicator (fun _ => 2*B) z := by
    filter_upwards [hFb, hgood] with z h1 h2
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      refine (norm_sub_le _ _).trans ?_
      have := hGb (q z)
      linarith
    · rw [Set.indicator_of_notMem hz, add_zero]
      exact h2 fun h => hz (subset_toMeasurable J bad h)
  refine (norm_integral_le_of_norm_le ((integrable_const a).add hind) h).trans ?_
  change ∫ z, a + T.indicator (fun _ => 2*B) z ∂J ≤ a + 2*B*β
  rw [integral_add (integrable_const a) hind, integral_indicator_const _ hTm, integral_const,
    probReal_univ, one_smul, smul_eq_mul]
  have h1 : J.real T ≤ β := by
    refine ENNReal.toReal_le_of_le_ofReal hβ ?_
    rw [hT, measure_toMeasurable]
    exact hbad
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*B by positivity)]

/-- A patch has at most `(2m+1)^2` sites. -/
theorem card_patch_le {R : ℕ} (x : Site R R) (m : ℕ) :
    (Compact.ball x m).card ≤ (2*m+1)^2 := by
  unfold Compact.ball SigmaModel.square
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, sq]

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The reverse step from `V` is coupled to the residual field at `V`, and the two differ at a
given site with probability at most `h`. -/
def Coupled (D : Chain s hs) (r : Rules) (E : Reference D true) (j : Fin s.J)
    (V : Level s true j.succ) (h : ℝ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (J : Measure Z) (u q : Z → Level s true j.castSucc),
    IsProbabilityMeasure J ∧ Measurable u ∧ Measurable q ∧
    J.map q = Cal.residual D r j V ∧ E.reverse.steps j V = J.map u ∧
    (∀ᵐ z ∂J, u z ∈ levelSupport D r.t true j.castSucc) ∧
    ∀ P : Finset (s.LevelSite true j.castSucc),
      J {z | ∃ x ∈ P, u z x ≠ q z x} ≤ ENNReal.ofReal (P.card * h)

/-- The coupling at strong coupling. -/
theorem coupled_step (r : Rules) (hr : r.Valid) :
    ∃ B c b₀ H₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧ 1 ≤ H₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H → r.ChainInput D →
      ∀ E : Reference D true, E.Valid r →
      ∀ j : Fin s.J, b₀ ≤ D.b j.val →
      ∀ V : Level s true j.succ, V ∈ levelSupport D r.t true j.succ →
        Coupled D r E j V (B * Real.exp (-c * D.b j.val)) := by
  obtain ⟨B, c, b₀, hB, hc, hb₀, hpatch⟩ := history_patch r hr
  obtain ⟨H₀, hH₀, hsup⟩ := CalReverseStepSupport.proof r hr
  refine ⟨B, c, b₀, H₀, hB, hc, hb₀, hH₀, fun s hs D hH hD E hE j hb V hV => ?_⟩
  have S := CalResidualAgreement.stageFacts (D := D) hr hD j
  have hres := S.residual V hV
  have hchart : ∀ᵐ q ∂Cal.residual D r j V, q ∈ chart r.t.τ :=
    hres.2.mono fun q hq => S.disk V hV q hq
  have hP := hpatch s hs D hD j hb
  have hK := (hsup s hs D hH hD true j).1 V hV
  have hrev := hE.2.2.2.2.1.2.1 j V hV
  let := (D.steps true j).order
  obtain ⟨hJ, hmap, hu, hbad⟩ := hP V hres.1 hchart
  have hq : Measurable (fun z : (Config (s.grid hs true j).X s.n ×
      Config (s.grid hs true j).Y s.n) × (D.steps true j).data.Collection => z.1.1) :=
    measurable_fst.comp measurable_fst
  refine ⟨_, inferInstance, _, _, _, hJ, hu, hq, hmap, hrev, ?_, hbad⟩
  exact ae_of_ae_map hu.aemeasurable (mem_ae_iff.2 hK.2)

/-- **The reverse step against the residual field.** If two bounded tests are close whenever
the fields agree on a patch with small chords, their means are close. -/
theorem transport {r : Rules} {E : Reference D true} {j : Fin s.J} {V : Level s true j.succ}
    {h t ε CT B a : ℝ} (hcp : Coupled D r E j V h) {T : s.LevelSite true j.castSucc → Amb s.n}
    (hT : ∀ e : Bond (s.sideAt true j.castSucc), ‖T e.tip - T e.1‖ ≤ ε/16)
    (htail : ∀ x, Cal.residual D r j V {q | ε/16 + CT*ε^3 < ‖(q x : Amb s.n) - T x‖} ≤
      ENNReal.ofReal t)
    (hε : 0 ≤ ε) (hCT : CT*ε^2 ≤ 1/16) (hh : 0 ≤ h) (ht : 0 ≤ t) (hB : 0 ≤ B) (ha : 0 ≤ a)
    {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [MeasurableSpace V']
    [BorelSpace V'] [SecondCountableTopology V'] {F G : Level s true j.castSucc → V'}
    (hF : Measurable F) (hFb : ∀ u ∈ levelSupport D r.t true j.castSucc, ‖F u‖ ≤ B)
    (hG : Measurable G) (hGb : ∀ q, ‖G q‖ ≤ B) (x : s.LevelSite true j.castSucc) (m : ℕ)
    (hgood : ∀ u q : Level s true j.castSucc, u ∈ levelSupport D r.t true j.castSucc →
      Set.EqOn u q (Compact.ball x m) →
      (∀ e : Bond (s.sideAt true j.castSucc), e.1 ∈ Compact.ball x m →
        e.tip ∈ Compact.ball x m → chord q e ≤ ε) → ‖F u - G q‖ ≤ a) :
    ‖(∫ w, F w ∂E.reverse.steps j V) - ∫ w, G w ∂Cal.residual D r j V‖ ≤
      a + 2*B*((2*(m : ℝ)+1)^2 * (h+t)) := by
  obtain ⟨Z, _, J, u, q, hJ, hu, hq, hmap, hrev, hsupp, hundo⟩ := hcp
  let P := Compact.ball x m
  let tail := fun y : s.LevelSite true j.castSucc =>
    {w : Level s true j.castSucc | ε/16 + CT*ε^3 < ‖(w y : Amb s.n) - T y‖}
  let bad := {z | ∃ y ∈ P, u z y ≠ q z y} ∪ ⋃ y ∈ P, q ⁻¹' tail y
  have hbad : J bad ≤ ENNReal.ofReal ((2*(m : ℝ)+1)^2 * (h+t)) := by
    have h1 : J (⋃ y ∈ P, q ⁻¹' tail y) ≤ ENNReal.ofReal (P.card * t) := by
      refine (measure_biUnion_finset_le P _).trans ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine Finset.sum_le_sum fun y _ => ?_
      refine (Measure.le_map_apply hq.aemeasurable _).trans ?_
      rw [hmap]
      exact htail y
    refine (measure_union_le _ _).trans ((add_le_add (hundo P) h1).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (add_nonneg hh ht))
    exact_mod_cast card_patch_le x m
  rw [hrev]
  refine norm_integral_sub_le_of_coupling hu hq hmap hF hG ha hB (by positivity)
    (hsupp.mono fun z hz => hFb _ hz) hGb hbad ?_
  filter_upwards [hsupp] with z hz hnot
  have hag : Set.EqOn (u z) (q z) P := fun y hy => by
    by_contra hne
    exact hnot (Or.inl ⟨y, hy, hne⟩)
  have hnear : ∀ y ∈ P, ‖(q z y : Amb s.n) - T y‖ ≤ ε/16 + CT*ε^3 := fun y hy => by
    refine le_of_not_gt fun hlt => hnot (Or.inr ?_)
    exact Set.mem_biUnion hy hlt
  refine hgood _ _ hz hag fun e he1 he2 => ?_
  have h3 : CT*ε^3 ≤ ε/16 := by
    have := mul_le_mul_of_nonneg_right hCT hε
    nlinarith
  have h4 := hnear _ he1
  have h5 := hnear _ he2
  have h6 := hT e
  rw [norm_sub_rev] at h5 h6
  have h7 := norm_sub_le_norm_sub_add_norm_sub (q z e.1 : Amb s.n) (T e.1) (q z e.tip)
  have h8 := norm_sub_le_norm_sub_add_norm_sub (T e.1) (T e.tip) (q z e.tip : Amb s.n)
  unfold chord
  linarith

end SigmaModel.CalCancelLocalisation
