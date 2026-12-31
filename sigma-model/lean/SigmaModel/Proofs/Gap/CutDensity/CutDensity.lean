module

public import SigmaModel.Statements.Gap.Cuts
import SigmaModel.Proofs.Gap.DirectInfluence.Influence
import SigmaModel.Proofs.Gap.GoodRing.Mass

/-! # GapCutDensity
All-point density factorization and comparison for a corner and disjoint boxes, P2:L5853–5858.
A conditional density with fewer fixed sites is a mass-weighted average of the densities
with all exterior sites fixed. Compare every pair of full prescriptions before taking
these averages to retain one interaction bound per piece.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapCutDensity

open Gap GapBadSide

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

private theorem averaged_mass (h : v.increments C c) {P E : v.Sites} (hPE : P ⊆ E)
    (q : v.Array) :
    Integrable (fun z => v.mass E (probPatch P q z)) (prodBase v) ∧
      ∫ z, v.mass E (probPatch P q z) ∂prodBase v = v.mass P q := by
  let F (z : v.Array) := v.mass E (probPatch P q z)
  have hm : Measurable F := by
    simp only [F, mass_eq_toReal]
    exact (measurable_lmass v E).ennreal_toReal.comp (Prescribed.measurable_patch_right P q)
  have hp (z : v.Array) : 0 < F z := mass_pos h E _
  have hl : ∫⁻ z, ENNReal.ofReal (F z) ∂prodBase v = ENNReal.ofReal (v.mass P q) := by
    simp only [F, ofReal_mass h]
    exact (lmass_eq_lintegral v hPE q).symm
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    change (∫⁻ z, ENNReal.ofReal ‖F z‖ ∂prodBase v) < ∞
    have habs (z : v.Array) : |F z| = F z := abs_of_pos (hp z)
    simp_rw [Real.norm_eq_abs, habs, hl]
    exact ENNReal.ofReal_lt_top
  · change ∫ z, F z ∂prodBase v = _
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => (hp z).le)
      hm.aestronglyMeasurable, hl, ENNReal.toReal_ofReal (mass_pos h P q).le]

private theorem patch_mass_eq {E : v.Sites} {q r : v.Array}
    (h : ∀ x ∈ E, q x = r x) : v.mass E q = v.mass E r := by
  rw [VertexLaw.mass, VertexLaw.mass, Prescribed.patch_eq_of_agree E h]

private theorem mass_patch_pair {S P E : v.Sites} (hSE : Disjoint S E)
    (q z : v.Array) :
    let r := probPatch (E \ P) z q
    v.mass (S ∪ E) (probPatch (S ∪ P) q z) = v.mass (S ∪ E) r ∧
      v.mass E (probPatch P q z) = v.mass E r := by
  dsimp only
  constructor <;> apply patch_mass_eq
  · intro x hx
    rcases Finset.mem_union.mp hx with hs | he
    · have hne := Finset.disjoint_left.mp hSE hs
      simp [probPatch, hs, hne]
    · by_cases hp : x ∈ P
      · simp [probPatch, hp]
      · have hns : x ∉ S := fun hs => Finset.disjoint_left.mp hSE hs he
        simp [probPatch, hp, he, hns]
  · intro x hx
    by_cases hp : x ∈ P <;> simp [probPatch, hp, hx]

private theorem compare_masses (h : v.increments C c) {S P E : v.Sites}
    (hPE : P ⊆ E) (hSE : Disjoint S E) (q : v.Array) (k : ℝ) :
    (∀ z, v.conditionalDensity S E (probPatch (E \ P) z q) ≤ k) →
      v.conditionalDensity S P q ≤ k := by
  have h₁ : S ∪ P ⊆ S ∪ E := Finset.union_subset_union (fun _ hx => hx) hPE
  obtain ⟨hIn, hn⟩ := averaged_mass h h₁ q
  obtain ⟨hId, hd⟩ := averaged_mass h hPE q
  intro hk
  rw [VertexLaw.conditionalDensity, div_le_iff₀ (mass_pos h P q), ← hn, ← hd,
    ← integral_const_mul]
  apply integral_mono hIn (hId.const_mul k)
  intro z
  let r := probPatch (E \ P) z q
  obtain ⟨he₁, he₂⟩ := mass_patch_pair (P := P) hSE q z
  simp only [he₁, he₂]
  exact (div_le_iff₀ (mass_pos h E r)).mp (hk z)

private theorem compare_masses_lower (h : v.increments C c) {S P E : v.Sites}
    (hPE : P ⊆ E) (hSE : Disjoint S E) (q : v.Array) (k : ℝ) :
    (∀ z, k ≤ v.conditionalDensity S E (probPatch (E \ P) z q)) →
      k ≤ v.conditionalDensity S P q := by
  have h₁ : S ∪ P ⊆ S ∪ E := Finset.union_subset_union (fun _ hx => hx) hPE
  obtain ⟨hIn, hn⟩ := averaged_mass h h₁ q
  obtain ⟨hId, hd⟩ := averaged_mass h hPE q
  intro hk
  rw [VertexLaw.conditionalDensity, le_div_iff₀ (mass_pos h P q), ← hn, ← hd,
    ← integral_const_mul]
  apply integral_mono (hId.const_mul k) hIn
  intro z
  let r := probPatch (E \ P) z q
  obtain ⟨he₁, he₂⟩ := mass_patch_pair (P := P) hSE q z
  simp only [he₁, he₂]
  exact (le_div_iff₀ (mass_pos h E r)).mp (hk z)

private theorem cond_pos (h : v.increments C c) (S P : v.Sites) (q : v.Array) :
    0 < v.conditionalDensity S P q :=
  div_pos (mass_pos h _ _) (mass_pos h _ _)

private theorem cond_le (hC : 0 < C) (hc : 0 < c) (h : v.increments C c)
    (A S P Q K : v.Sites) (hSA : S ⊆ A)
    (hP : P ⊆ Finset.univ \ A) (hQ : Q ⊆ Finset.univ \ A)
    (hKP : K ⊆ P) (hKQ : K ⊆ Q) (q : v.Array) :
    v.conditionalDensity S P q ≤
      Real.exp (interaction C c A (Finset.univ \ (A ∪ K))) * v.conditionalDensity S Q q := by
  let E : v.Sites := Finset.univ \ A
  let T : v.Sites := Finset.univ \ (A ∪ K)
  let R := Real.exp (interaction C c A T)
  have hAE : Disjoint A E :=
    Finset.disjoint_left.mpr fun _ hx he => (Finset.mem_sdiff.mp he).2 hx
  have hSE : Disjoint S E := Finset.disjoint_of_subset_left hSA hAE
  have hAT : Disjoint A T := by
    refine Finset.disjoint_left.mpr fun x hx ht => ?_
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ hx)
  refine compare_masses h hP hSE q _ fun z => ?_
  let r := probPatch (E \ P) z q
  have hR : 0 < R := Real.exp_pos _
  have hbound : v.conditionalDensity S E r / R ≤ v.conditionalDensity S Q q := by
    refine compare_masses_lower h hQ hSE q _ fun w => ?_
    let t := probPatch (E \ Q) w q
    have hrt : ∀ x ∉ T, r x = t x := by
      intro x hx
      have hxAK : x ∈ A ∪ K := by
        simpa only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hx
      rcases Finset.mem_union.mp hxAK with ha | hk
      · simp [r, t, probPatch, E, ha]
      · simp [r, t, probPatch, hKP hk, hKQ hk]
    have hlog := GapDirectInfluence.proof X v C c hC hc h A T S hAT hSA r t hrt
    have hle := (Real.log_le_iff_le_exp (div_pos (cond_pos h S E r)
      (cond_pos h S E t))).mp (abs_le.mp hlog).2
    rw [div_le_iff₀ hR]
    exact ((div_le_iff₀ (cond_pos h S E t)).mp hle).trans_eq (mul_comm _ _)
  exact ((div_le_iff₀ hR).mp hbound).trans_eq (mul_comm _ _)

private theorem cond_log_difference_le (hC : 0 < C) (hc : 0 < c) (h : v.increments C c)
    (A S P Q K : v.Sites) (hSA : S ⊆ A)
    (hP : P ⊆ Finset.univ \ A) (hQ : Q ⊆ Finset.univ \ A)
    (hKP : K ⊆ P) (hKQ : K ⊆ Q) (q : v.Array) :
    |Real.log (v.conditionalDensity S P q) - Real.log (v.conditionalDensity S Q q)| ≤
      interaction C c A (Finset.univ \ (A ∪ K)) := by
  have hp := cond_pos h S P q
  have hq := cond_pos h S Q q
  have h₁ := Real.log_le_log hp (cond_le hC hc h A S P Q K hSA hP hQ hKP hKQ q)
  have h₂ := Real.log_le_log hq (cond_le hC hc h A S Q P K hSA hQ hP hKQ hKP q)
  rw [Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp] at h₁
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem chain_log (h : v.increments C c) (S T P : v.Sites) (q : v.Array) :
    Real.log (v.conditionalDensity (S ∪ T) P q) =
      Real.log (v.conditionalDensity S P q) +
        Real.log (v.conditionalDensity T (S ∪ P) q) := by
  simp only [VertexLaw.conditionalDensity, Real.log_div (mass_pos h _ _).ne'
    (mass_pos h _ _).ne', Finset.union_assoc]
  rw [Finset.union_left_comm S T P]
  ring

private theorem pieces_log (hC : 0 < C) (hc : 0 < c) (h : v.increments C c)
    {m : ℕ} (B Y U₀ : Fin m → v.Sites) (P : v.Sites)
    (hY : ∀ i, Y i ⊆ B i) (hP : ∀ i, Disjoint P (B i))
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hU₀ : ∀ i, U₀ i ⊆ P) (q : v.Array) (s : Finset (Fin m)) :
    |Real.log (v.conditionalDensity (s.biUnion Y) P q) -
      ∑ i ∈ s, Real.log (v.conditionalDensity (Y i) (U₀ i) q)| ≤
      ∑ i ∈ s, interaction C c (B i) (Finset.univ \ (B i ∪ U₀ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [VertexLaw.conditionalDensity, (mass_pos h P q).ne']
  | insert i s hi ih =>
    let Q := s.biUnion Y ∪ P
    have hQi : Q ⊆ Finset.univ \ B i := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hxi
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨j, hjs, hyj⟩ := Finset.mem_biUnion.mp hx
        have hji : j ≠ i := fun he => hi (he ▸ hjs)
        exact Finset.disjoint_left.mp (hB j i hji) (hY j hyj) hxi
      · exact Finset.disjoint_left.mp (hP i) hx hxi
    have hUQ : U₀ i ⊆ Q := fun _ hx => Finset.mem_union_right _ (hU₀ i hx)
    have hstep := cond_log_difference_le hC hc h (B i) (Y i) Q (U₀ i) (U₀ i)
      (hY i) hQi (hUQ.trans hQi) hUQ (fun _ hx => hx) q
    rw [Finset.biUnion_insert, Finset.union_comm (Y i) (s.biUnion Y),
      chain_log h, Finset.sum_insert hi, Finset.sum_insert hi]
    have he : Real.log (v.conditionalDensity (s.biUnion Y) P q) +
          Real.log (v.conditionalDensity (Y i) Q q) -
          (Real.log (v.conditionalDensity (Y i) (U₀ i) q) +
            ∑ j ∈ s, Real.log (v.conditionalDensity (Y j) (U₀ j) q)) =
        (Real.log (v.conditionalDensity (Y i) Q q) -
          Real.log (v.conditionalDensity (Y i) (U₀ i) q)) +
        (Real.log (v.conditionalDensity (s.biUnion Y) P q) -
          ∑ j ∈ s, Real.log (v.conditionalDensity (Y j) (U₀ j) q)) := by ring
    change |Real.log (v.conditionalDensity (s.biUnion Y) P q) +
        Real.log (v.conditionalDensity (Y i) Q q) -
        (Real.log (v.conditionalDensity (Y i) (U₀ i) q) +
          ∑ j ∈ s, Real.log (v.conditionalDensity (Y j) (U₀ j) q))| ≤ _
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add hstep ih)

end SigmaModel.GapCutDensity

namespace SigmaModel

open Gap GapBadSide GapCutDensity

theorem GapCutDensity.proof : GapCutDensity.Stmt := by
  intro X _ v C c hC hc h m B Y U₀ V hYV hB U hU₀ q
  have hUV : U ⊆ Finset.univ \ V := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hv => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hv)⟩
  have hcorner := cond_log_difference_le hC hc h V V U ∅ ∅ (fun _ hx => hx)
    hUV (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _) q
  have e₀ : v.conditionalDensity V ∅ q = v.density V q := by
    simp [VertexLaw.conditionalDensity, VertexLaw.density]
  rw [e₀, Finset.union_empty] at hcorner
  have hP (i : Fin m) : Disjoint (V ∪ U) (B i) := by
    refine Finset.disjoint_left.mpr fun x hx hxi => ?_
    rcases Finset.mem_union.mp hx with hv | hu
    · exact Finset.disjoint_left.mp (hYV i).2 hv hxi
    · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxi⟩))
  have hpieces := pieces_log hC hc h B Y U₀ (V ∪ U) (fun i => (hYV i).1) hP hB
    (fun i x hx => Finset.mem_union_right _ (hU₀ i hx)) q Finset.univ
  have hV : 0 < v.density V q := e₀ ▸ cond_pos h V ∅ q
  have hprod : 0 < ∏ i, v.conditionalDensity (Y i) (U₀ i) q :=
    Finset.prod_pos fun i _ => cond_pos h (Y i) (U₀ i) q
  change |Real.log (v.conditionalDensity (V ∪ Finset.univ.biUnion Y) U q /
    (v.density V q * ∏ i, v.conditionalDensity (Y i) (U₀ i) q))| ≤ _
  rw [Real.log_div (cond_pos h _ _ q).ne' (mul_pos hV hprod).ne',
    Real.log_mul hV.ne' hprod.ne', Real.log_prod (fun i _ => (cond_pos h (Y i) (U₀ i) q).ne'),
    chain_log h]
  let a := Real.log (v.conditionalDensity V U q)
  let b := Real.log (v.conditionalDensity (Finset.univ.biUnion Y) (V ∪ U) q)
  let d := Real.log (v.density V q)
  let e := ∑ i, Real.log (v.conditionalDensity (Y i) (U₀ i) q)
  change |a + b - (d + e)| ≤ _
  rw [show a + b - (d + e) = (a - d) + (b - e) by ring]
  exact (abs_add_le _ _).trans (add_le_add hcorner hpieces)

end SigmaModel
