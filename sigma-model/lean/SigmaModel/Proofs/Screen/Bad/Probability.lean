module

public import SigmaModel.Proofs.Screen.Bad.Iteration
public import SigmaModel.Proofs.Screen.Bad.Trace
public import SigmaModel.Proofs.Cluster.Local.BadLocal
public import SigmaModel.Proofs.Cluster.Routing.ArcSupport
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Cluster.Chains.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# ScreenBadProbability
Successive exterior weighting and separation of the chosen squares, L6159–L6167.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Bg ScreenBad

noncomputable section

private theorem collar_separated {t w : ℕ} {X Y Q : Finset (Site t w)}
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, 2 ≤ siteMaxDist x y) (hQ : Q ⊆ Y) :
    exteriorNeighbours Q ⊆ (↑X : Set (Site t w))ᶜ := by
  rintro y ⟨_, x, hx, i, hi⟩
  change y ∉ X
  intro hy
  have hd := hsep y hy x (hQ hx)
  have hle : siteDist y x ≤ 1 := by
    rcases hi with rfl | hi
    · rw [PathGeometry.dist_comm]
      exact PathGeometry.dist_step_le (x, i)
    · rw [hi]
      exact PathGeometry.dist_step_le (y, i)
  have := ScreenRouting.maxDist_le_dist y x
  omega

private theorem bounded_event {Ω : Type*} [MeasurableSpace Ω] (E : Set Ω)
    (hE : MeasurableSet E) : BoundedTest (E.indicator fun _ => (1 : ℝ)) := by
  refine ⟨measurable_const.indicator hE, 1, ?_⟩
  intro q
  by_cases h : q ∈ E <;> simp [Set.indicator, h]

private theorem product_event {Ω V : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset V)
    (E : V → Set Ω) (hE : ∀ v, MeasurableSet (E v)) :
    (∫ q, ∏ v ∈ I, (E v).indicator (fun _ => (1 : ℝ)) q ∂μ) =
      (μ {q | ∀ v ∈ I, q ∈ E v}).toReal := by
  classical
  let A := {q | ∀ v ∈ I, q ∈ E v}
  have hA : MeasurableSet A := by
    have he : A = ⋂ v ∈ I, E v := by ext q; simp [A]
    rw [he]
    exact MeasurableSet.biInter (Finset.countable_toSet I) fun v _ => hE v
  have he (q : Ω) :
      (∏ v ∈ I, (E v).indicator (fun _ => (1 : ℝ)) q) = A.indicator (fun _ => 1) q := by
    by_cases h : q ∈ A
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_eq_one fun v hv => Set.indicator_of_mem (h v hv) _
    · rw [Set.indicator_of_notMem h]
      change ¬ ∀ v ∈ I, q ∈ E v at h
      push Not at h
      obtain ⟨v, hv, hn⟩ := h
      exact Finset.prod_eq_zero hv (Set.indicator_of_notMem hn _)
  simp_rw [he]
  rw [integral_indicator hA, integral_const]
  simp [Measure.real, A]

private theorem chosen_trace_product {n L J t w : ℕ} {β : ℝ} (B : ℕ → ℝ)
    (W : ℕ) (C : ℝ) (hC : 1 ≤ C) (μ : Measure (Config (Site t w) n))
    {V : Type*} [Fintype V] (X : V → Finset (Site t w))
    (hsep : ∀ v z, v ≠ z → ∀ x ∈ X v, ∀ y ∈ X z, 4 * W ≤ siteMaxDist x y)
    (hsparse : ∀ I : Finset (Site t w × ℕ), (∀ a ∈ I, a.2 ≤ J) →
      (∀ a ∈ I, ∀ b ∈ I, a ≠ b → 4 * W ≤ siteMaxDist a.1 b.1) →
      (∫ q, ∏ a ∈ I, screenTraceTest L (L ^ J) a.2 β (B a.2) a.1 q ^ 2 ∂μ) ≤ C ^ I.card)
    (hW : 0 < W)
    (f : V → Config (Site t w) n → ℝ)
    (hf : ∀ v, f v = (fun _ => 1) ∨ ∃ j ≤ J, ∃ z ∈ X v,
      square z (L ^ j) ⊆ X v ∧ f v = fun q => screenTraceTest L (L ^ J) j β (B j) z q ^ 2) :
    (∫ q, ∏ v, f v q ∂μ) ≤ C ^ Fintype.card V := by
  classical
  let I : Finset V := Finset.univ.filter (fun v => f v ≠ fun _ => 1)
  have hchoice (v : I) : ∃ a : Site t w × ℕ, a.2 ≤ J ∧ a.1 ∈ X v ∧
      f v = fun q => screenTraceTest L (L ^ J) a.2 β (B a.2) a.1 q ^ 2 := by
    rcases hf v with h | ⟨j, hj, z, hz, _, he⟩
    · exact False.elim ((Finset.mem_filter.mp v.property).2 h)
    · exact ⟨(z, j), hj, hz, he⟩
  choose a ha using hchoice
  have hinj : Function.Injective a := by
    intro v z he
    by_contra hne
    have hvz : (v : V) ≠ z := fun eq => hne (Subtype.ext eq)
    have hd := hsep v z hvz (a v).1 (ha v).2.1 (a z).1 (ha z).2.1
    rw [he, ScreenChains.maxDist_self] at hd
    omega
  let T := I.attach.image a
  have hTj : ∀ p ∈ T, p.2 ≤ J := by
    intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    exact (ha v).1
  have hTs : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → 4 * W ≤ siteMaxDist p.1 p'.1 := by
    intro p hp p' hp' hne
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp'
    exact hsep v z (fun he => hne (congrArg a (Subtype.ext he)))
      (a v).1 (ha v).2.1 (a z).1 (ha z).2.1
  have he (q : Config (Site t w) n) : (∏ v, f v q) =
      ∏ p ∈ T, screenTraceTest L (L ^ J) p.2 β (B p.2) p.1 q ^ 2 := by
    rw [show (∏ v, f v q) = ∏ v ∈ I, f v q from
      (Finset.prod_filter_of_ne fun v _ h => by
        exact fun he => h (congrFun he q)).symm]
    rw [show T = I.attach.image a from rfl, Finset.prod_image hinj.injOn]
    rw [← Finset.prod_attach I (fun v => f v q)]
    exact Finset.prod_congr rfl fun v _ => congrFun (ha v).2.2 q
  simp_rw [he]
  refine (hsparse T hTj hTs).trans ?_
  apply pow_le_pow_right₀ hC
  rw [show T = I.attach.image a from rfl, Finset.card_image_of_injective _ hinj,
    Finset.card_attach]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem ScreenBadProbability.proof_of (hbadReplace : ScreenBadReplace.Stmt)
    (hsparse : ScreenSparseTraceProduct.Stmt) : ScreenBadProbability.Stmt := by
  classical
  intro n L hn hL hdy K ε hK hε
  obtain ⟨C₁, hC₁, hreplace⟩ := hbadReplace n L hn hL K ε hK hε
  obtain ⟨C₂, hC₂, hprod⟩ := hsparse n L hn hL hdy K hK
  refine ⟨C₁ * C₂, mul_pos hC₁ (zero_lt_one.trans_le hC₂), ?_⟩
  intro β p B J k hdata hp r₀ W R S _ hex hmom hS a b t w _ _ _ _ ht hw hT o η
  let μ := torusLaw β t w n
  let : IsProbabilityMeasure μ := (TorusDisintegration.proof n (by omega) β t w).1
  let X (v : Site a b) := screenBox S (screenVertex o S v)
  let bad (v : Site a b) := {q : Config (Site t w) n | screenBadWitness hn β ε o S η q v}
  have hlocal (v : Site a b) := ScreenBadLocal.proof n a b t w S hn hT β ε o v η
  refine ⟨fun v => (hlocal v).1, ?_⟩
  intro A hA
  let δ := C₁ / (1 + (k : ℝ) * Real.log L)
  have hδ : 0 ≤ δ := by
    have hLog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
    dsimp [δ]
    positivity
  have hsep (v z : A) (hne : v ≠ z) (x : Site t w) (hx : x ∈ X v)
      (y : Site t w) (hy : y ∈ X z) : 6 * S ≤ siteMaxDist x y :=
    (ScreenChainGeometry.proof a b t w S hT o).2.1 v z
      (hA v v.property z z.property (fun he => hne (Subtype.ext he))) x hx y hy
  let E (v : A) := (bad v).indicator (fun _ => (1 : ℝ))
  let P (v : A) (f : Config (Site t w) n → ℝ) :=
    f = (fun _ => 1) ∨ ∃ j ≤ J, ∃ z ∈ X v, square z (L ^ j) ⊆ X v ∧
      f = fun q => screenTraceTest L r₀ j β (B j) z q ^ 2
  let agree (v : A) (q q' : Config (Site t w) n) := Set.EqOn q q' (↑(X v) : Set _)ᶜ
  have hβ : 0 < β := by have := hdata.1; linarith
  have hB : ∀ j ≤ J, 0 < B j := fun j hj => zero_lt_one.trans_le (hdata.2.2 j hj).1
  have H : ReplacementData μ δ E P agree := by
    refine ⟨hδ, fun v => bounded_event _ (hlocal v).1, ?_, ?_, ?_, ?_⟩
    · intro v f hf
      rcases hf with rfl | ⟨j, hj, z, _, _, rfl⟩
      · exact BoundedTest.one
      · obtain ⟨hm, hb, _⟩ := trace_test (n := n) (r := r₀) hn hL hβ (hB j hj) z
        exact ⟨hm.pow_const 2, β ^ 2, fun q =>
          ⟨sq_nonneg _, pow_le_pow_left₀ (hb q).1 (hb q).2 _⟩⟩
    · intro v z hne q q' he
      have hOn : Set.EqOn q q' (X z) := by
        intro x hx
        apply he
        change x ∉ X v
        intro hx'
        have hd := hsep v z hne x hx' x hx
        rw [ScreenChains.maxDist_self] at hd
        have := hT.1
        omega
      have hh := (hlocal z).2.2.1 q q' hOn
      change (bad z).indicator (fun _ => (1 : ℝ)) q =
        (bad z).indicator (fun _ => (1 : ℝ)) q'
      simp only [Set.indicator, bad, Set.mem_ofPred_eq]
      exact if_congr hh rfl rfl
    · intro v z hne f hf q q' he
      rcases hf with rfl | ⟨j, hj, x, _, hsub, rfl⟩
      · rfl
      · have hs : ∀ x ∈ X v, ∀ y ∈ X z, 2 ≤ siteMaxDist x y := by
          intro x hx y hy
          have := hsep v z hne x hx y hy
          have := hT.1
          omega
        obtain ⟨_, _, hl⟩ := trace_test (n := n) (r := r₀) hn hL hβ (hB j hj) x
        exact congrArg (fun r : ℝ => r ^ 2) (hl q q' (he.mono (collar_separated hs hsub)))
    · intro v F hF hExt
      obtain ⟨f, hf, hineq⟩ := hreplace β B J k hdata a b t w hT o v η F hF.1 hF.2 hExt
      exact ⟨f, hf, by simpa [E, bad, Set.indicator, δ] using hineq⟩
  obtain ⟨f, hf, hineq⟩ := successive_replacements μ δ E P agree H
    (Finset.univ : Finset A) (fun _ => 1) BoundedTest.one (fun _ _ _ _ _ => rfl)
  have hprod' : (∫ q, ∏ v : A, f v q ∂μ) ≤ C₂ ^ Fintype.card A := by
    apply chosen_trace_product (J := J) (L := L) B W C₂ hC₂ μ (fun v : A => X v) ?_
      (hprod β p B J hdata hp hex hmom t w ht hw) ?_ f
      (fun v => hf v (Finset.mem_univ _))
    · intro v z hne x hx y hy
      have := hsep v z hne x hx y hy
      omega
    · unfold W screenWidth r₀
      exact Nat.mul_pos (by decide) (pow_pos (by omega) _)
  have hInt := product_event μ (Finset.univ : Finset A) (fun v : A => bad v) (fun v => (hlocal v).1)
  have heq : {q | ∀ v : A, q ∈ bad v} =
      {q | ∀ v ∈ A, screenBadWitness hn β ε o S η q v} := by
    ext q
    exact ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v v.property⟩
  simp only [one_mul, Finset.card_univ] at hineq
  change (∫ q, ∏ v : A, (bad v).indicator (fun _ => (1 : ℝ)) q ∂μ) ≤ _ at hineq
  rw [hInt] at hineq
  simp only [Finset.mem_univ, true_implies] at hineq
  rw [heq] at hineq
  have hReal := hineq.trans (mul_le_mul_of_nonneg_left hprod' (pow_nonneg hδ _))
  rw [← mul_pow, Fintype.card_coe] at hReal
  have hcoef : δ * C₂ = C₁ * C₂ / (1 + (k : ℝ) * Real.log L) := by
    dsimp [δ]
    ring
  rw [hcoef] at hReal
  have hnonneg : 0 ≤ C₁ * C₂ / (1 + (k : ℝ) * Real.log L) := by
    rw [← hcoef]
    exact mul_nonneg hδ (zero_le_one.trans hC₂)
  rw [← ENNReal.ofReal_pow hnonneg]
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (pow_nonneg hnonneg _)]
  exact hReal

end

end SigmaModel
