module

public import SigmaModel.Statements.Gap.Actual
public import SigmaModel.Proofs.Gap.Parallel.Separation
public import SigmaModel.Proofs.Gap.Parallel.Variation
public import SigmaModel.Proofs.Gap.PairsFail.Bands
public import SigmaModel.Proofs.Excess.LocalBands.Closed.CountBandsLocal
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-!
# GapParallel, P2:L5787–5806: uniform parallel separation

Target: `GapParallel.Stmt`. The two vertex windows are simulated from the retained
microscopic spins (`CalForwardLocal`, l.tilt.forward), the retained sets stay separated
(`retained_bands`), and the torus band estimate (`CountBandsLocal`, `CountBandsCyclic`)
bounds the variation from product of these spins.

`CalForwardLocal` has no proof in the library, so it is a hypothesis of the theorem.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapParallel

open Compact Stiff Cal Gap

private theorem forLargeRules_of {P : Cal.Rules → Prop} (h : ∀ r, r.Valid → P r) :
    Cal.ForLargeRules P := by
  unfold Cal.ForLargeRules
  intros
  refine ⟨2, le_rfl, ?_⟩
  intros
  refine ⟨1, one_pos, ?_⟩
  intros
  refine ⟨1, one_pos, ?_⟩
  intros
  exact h _ (by assumption)

/-- The final vertex draw of the experiment has the law of the vertex system. -/
theorem vertex_marginal {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D false) (r : Cal.Rules) (hE : E.Valid r)
    [NeZero (s.sideAt false (Fin.last s.J) / s.mesh)]
    (hm : Measurable (Cal.energy (K := s.mesh) E.samplers
      (E.W r.t (Fin.last s.J)) r.a₂ r.cut)) :
    E.P.map Run.ω = (referenceVertex E r hm).law := by
  obtain ⟨-, -, -, hM, -, hL, -, hV, -, -⟩ := hE
  obtain ⟨hP, -, -, -, -, hobs, -, -, -, hjd⟩ := hM
  obtain ⟨-, hv, -, -, -, -, hdraws, hsplit⟩ := hL
  have hρ := (hV (Fin.last s.J)).1
  change E.observe (Fin.last s.J) ∘ₘ
    (D.laws false).LevelLaw r.t D.b (Fin.last s.J) = (referenceVertex E r hm).law at hρ
  rw [← hρ, ← hv]
  refine Measure.ext fun A hA => ?_
  have hω : Measurable (Run.ω : Run s false → _) := measurable_fst.comp measurable_snd
  have hc : Measurable (fun c : Core s false => c.2 (Fin.last s.J)) :=
    (measurable_pi_apply _).comp measurable_snd
  have e : E.P.map (Run.v (Fin.last s.J)) =
      (E.P.map Prod.fst).map (fun c : Core s false => c.2 (Fin.last s.J)) := by
    rw [Measure.map_map hc measurable_fst]
    rfl
  rw [Measure.map_apply hω hA, e,
    Measure.bind_apply hA (E.observe (Fin.last s.J)).aemeasurable,
    lintegral_map ((E.observe (Fin.last s.J)).measurable_coe hA) hc]
  conv_lhs => rw [hsplit]
  rw [Measure.compProd_apply (hω hA)]
  refine lintegral_congr fun c => ?_
  rw [hdraws c, show Prod.mk c ⁻¹' (Run.ω ⁻¹' A) = A ×ˢ Set.univ by
    ext d; simp [Run.ω], Measure.prod_prod, measure_univ, mul_one]

/-- The localized and the cyclic band estimates in one bound, with `min R (6b)` at most `6b`. -/
private theorem count_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, m = n → ∀ β : ℝ, β₀ ≤ β →
      ∀ (R s b : ℕ) [NeZero R], 3 ≤ R → 2 * s ≤ R → C * rBeta m β ≤ s → s ≤ b →
      ∀ (o : Site R R) (S T : Finset (Site R R)), S ∪ T ⊆ square o b →
        CountBandsSeparated s S T → countBandTV (n := m) β S T ≤
          ENNReal.ofReal (C * Real.sqrt ((6 * b : ℝ) / s) *
            Real.exp (-(c * s / rBeta m β))) := by
  obtain ⟨C₁, c₁, β₁, hC₁, hc₁, -, h₁⟩ := CountBandsCyclic.proof n hn
  obtain ⟨C₂, c₂, β₂, hC₂, hc₂, -, h₂⟩ := CountBandsLocal.proof n hn
  refine ⟨max C₁ C₂, min c₁ c₂, max β₁ β₂, lt_max_of_lt_left hC₁, lt_min hc₁ hc₂, ?_⟩
  rintro m rfl β hβ R s b _ hR h2s hr hsb o S T hsq hsep
  have hr0 : 0 < rBeta m β := Real.exp_pos _
  have mono : ∀ (C' c' X : ℝ), 0 ≤ C' → C' ≤ max C₁ C₂ → min c₁ c₂ ≤ c' →
      X ≤ (6 * b : ℝ) / s →
      C' * Real.sqrt X * Real.exp (-(c' * s / rBeta m β)) ≤
        max C₁ C₂ * Real.sqrt ((6 * b : ℝ) / s) *
          Real.exp (-(min c₁ c₂ * s / rBeta m β)) := by
    intro C' c' X h0 h1 h2 h3
    refine mul_le_mul (mul_le_mul h1 (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
      (h0.trans h1)) ?_ (Real.exp_nonneg _)
      (mul_nonneg (h0.trans h1) (Real.sqrt_nonneg _))
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)) hr0.le))
  by_cases h6 : 6 * b < R
  · have hr₂ : C₂ * rBeta m β ≤ s :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0.le).trans hr
    refine (h₂ β ((le_max_right _ _).trans hβ) R s b hR h2s hr₂ hsb h6 o S T hsq hsep).trans ?_
    exact ENNReal.ofReal_le_ofReal (mono _ _ _ hC₂.le (le_max_right _ _) (min_le_right _ _)
      le_rfl)
  · have hr₁ : C₁ * rBeta m β ≤ s :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le).trans hr
    refine (h₁ β ((le_max_left _ _).trans hβ) R s hR h2s hr₁ S T hsep).trans ?_
    refine ENNReal.ofReal_le_ofReal (mono _ _ _ hC₁.le (le_max_left _ _) (min_le_left _ _) ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast not_lt.mp h6) (Nat.cast_nonneg _)

/-- `L^J` is at least a fixed multiple of `r_β` at fixed terminal strength `H`. -/
private theorem scale_le (s : Schedule) (hs : s.Valid) :
    rBeta s.n s.β / (rBeta s.n s.H * Real.exp s.D₀ * s.L) ≤ (s.L : ℝ) ^ s.J := by
  have hL : (2 : ℝ) ≤ s.L := by exact_mod_cast hs.2.1
  have hlog : 0 < Real.log s.L := Real.log_pos (by linarith)
  set x := (logLength s.n s.β - logLength s.n s.H - s.D₀) / Real.log s.L with hx
  have hJ : x - 1 ≤ (s.J : ℝ) := by
    change x - 1 ≤ (⌊x⌋₊ : ℝ)
    exact (Nat.sub_one_lt_floor x).le
  have e : rBeta s.n s.β / (rBeta s.n s.H * Real.exp s.D₀ * s.L) =
      Real.exp ((x - 1) * Real.log s.L) := by
    have h1 : (x - 1) * Real.log s.L =
        logLength s.n s.β - logLength s.n s.H - s.D₀ - Real.log s.L := by
      rw [sub_mul, one_mul, hx, div_mul_cancel₀ _ hlog.ne']
    rw [h1, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (by linarith), rBeta, rBeta,
      div_div, div_div, mul_assoc]
  rw [e, show (s.L : ℝ) ^ s.J = Real.exp ((s.J : ℝ) * Real.log s.L) by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJ hlog.le)

/-- An empty window is independent of every window, and any two windows have variation from
product at most one. -/
private theorem jointTV_trivial {I X : Type*} [MeasurableSpace X] (μ : Measure (I → X))
    [IsProbabilityMeasure μ] (S T : Finset I) :
    (S = ∅ ∨ T = ∅ → jointTV μ S T = 0) ∧ jointTV μ S T ≤ 1 := by
  have hS : Measurable fun (q : I → X) (x : S) => q x.val :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  have hT : Measurable fun (q : I → X) (x : T) => q x.val :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  constructor
  · intro hne
    have h := map_prodMk_of_const μ hS hT (by
      rcases hne with h | h
      · exact Or.inl ⟨fun x => absurd x.2 (by simp [h]),
          fun q => funext fun x => absurd x.2 (by simp [h])⟩
      · exact Or.inr ⟨fun x => absurd x.2 (by simp [h]),
          fun q => funext fun x => absurd x.2 (by simp [h])⟩)
    exact (congrArg (fun ν => Bg.tv ν _) h).trans (Bg.TotalVariation.self _)
  · have : IsProbabilityMeasure (μ.map fun q => ((fun x : S => q x.val),
        (fun x : T => q x.val))) :=
      (Measure.isProbabilityMeasure_map_iff (hS.prodMk hT).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (marginal μ S) :=
      (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (marginal μ T) :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
    exact Bg.TotalVariation.le_iff_event.mpr fun A _ =>
      ⟨prob_le_one.trans le_add_self, prob_le_one.trans le_add_self⟩

/-- The variation of two separated vertex windows: the simulation errors and the variation
from product of the retained spins. -/
private theorem jointTV_le_retained {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D false) (r : Cal.Rules) (hE : E.Valid r) (hn : 3 ≤ s.n)
    [NeZero (s.sideAt false (Fin.last s.J) / s.mesh)]
    (hm : Measurable (Cal.energy (K := s.mesh) E.samplers
      (E.W r.t (Fin.last s.J)) r.a₂ r.cut))
    [NeZero (s.sideAt false (0 : Fin (s.J + 1)))]
    (S T : (referenceVertex E r hm).Sites) (ρ : ℕ) (e₁ e₂ : ℝ)
    (hdis : Disjoint (retained s hs false S ρ) (retained s hs false T ρ))
    (κ : ∀ a : Fin 2, Kernel (Level s false 0) (![S, T] a → Cal.Vertex s.n))
    (K : Kernel (Level s false 0) (∀ a : Fin 2, ![S, T] a → Cal.Vertex s.n))
    (μ : Measure (Run s false × (∀ a : Fin 2, ![S, T] a → Cal.Vertex s.n)))
    (hκ : ∀ a, IsMarkovKernel (κ a)) (hK : IsMarkovKernel K) (hμ : IsProbabilityMeasure μ)
    (hfst : μ.map Prod.fst = E.P)
    (hjoint : μ.map (fun z => (z.1.q, z.2)) = (E.P.map Run.q) ⊗ₘ K)
    (hloc : ∀ a q q', Set.EqOn q q' (retained s hs false (![S, T] a) ρ) → κ a q = κ a q')
    (hind : ∀ I : Finset (Fin 2), (∀ a ∈ I, ∀ b ∈ I, a ≠ b →
        Disjoint (retained s hs false (![S, T] a) ρ) (retained s hs false (![S, T] b) ρ)) →
      ∀ q, (K.map fun z (a : I) => z a.val) q = Measure.pi (fun a : I => κ a.val q))
    (hmarg : ∀ a, μ.map (fun z => z.2 a) = E.P.map (fun z x => z.ω x.val))
    (herr₁ : μ.real {z | (fun x : S => z.1.ω x.val) ≠ z.2 0} ≤ e₁)
    (herr₂ : μ.real {z | (fun x : T => z.1.ω x.val) ≠ z.2 1} ≤ e₂) :
    jointTV (referenceVertex E r hm).law S T ≤ ENNReal.ofReal e₁ + ENNReal.ofReal e₂ +
      countBandTV (n := s.n) s.β (retained s hs false S ρ) (retained s hs false T ρ) := by
  have hE' := hE
  obtain ⟨-, -, -, ⟨hP, -⟩, -, ⟨hq, -⟩, -⟩ := hE
  have hlaw := vertex_marginal E r hE' hm
  have : Nonempty (Sph s.n) := by
    have := isProbabilityMeasure_sphUnif (show 0 < s.n by omega)
    exact nonempty_of_isProbabilityMeasure (sphUnif s.n)
  let p : Sph s.n := Classical.arbitrary _
  let B₀ := retained s hs false S ρ
  let B₁ := retained s hs false T ρ
  have hω : Measurable (Run.ω : Run s false → _) := measurable_fst.comp measurable_snd
  have hqm : Measurable (Run.q : Run s false → _) := measurable_fst.comp measurable_fst
  -- the two windows of the true draw
  let f₀ : Run s false → (S → Cal.Vertex s.n) := fun z x => z.ω x.val
  let f₁ : Run s false → (T → Cal.Vertex s.n) := fun z x => z.ω x.val
  have hf₀ : Measurable f₀ := Measurable.of_eval fun x => (measurable_pi_apply x.val).comp hω
  have hf₁ : Measurable f₁ := Measurable.of_eval fun x => (measurable_pi_apply x.val).comp hω
  -- the simulated windows
  let z₀ : (∀ a : Fin 2, ![S, T] a → Cal.Vertex s.n) → (S → Cal.Vertex s.n) := fun w => w 0
  let z₁ : (∀ a : Fin 2, ![S, T] a → Cal.Vertex s.n) → (T → Cal.Vertex s.n) := fun w => w 1
  have hz₀ : Measurable z₀ := measurable_pi_apply (0 : Fin 2)
  have hz₁ : Measurable z₁ := measurable_pi_apply (1 : Fin 2)
  -- kernels of the retained spins only
  let k₀ : Kernel (Level s false 0) (S → Cal.Vertex s.n) := κ 0
  let k₁ : Kernel (Level s false 0) (T → Cal.Vertex s.n) := κ 1
  have : IsMarkovKernel k₀ := hκ 0
  have : IsMarkovKernel k₁ := hκ 1
  have ext_meas : ∀ B : Finset (s.LevelSite false 0),
      Measurable fun (u : B → Sph s.n) (x : s.LevelSite false 0) =>
        if h : x ∈ B then u ⟨x, h⟩ else p := by
    intro B
    refine Measurable.of_eval fun x => ?_
    by_cases h : x ∈ B
    · simp only [h, dite_true]
      exact measurable_pi_apply _
    · simp only [h, dite_false]
      exact measurable_const
  let η₀ : Kernel (B₀ → Sph s.n) (S → Cal.Vertex s.n) := k₀.comap _ (ext_meas B₀)
  let η₁ : Kernel (B₁ → Sph s.n) (T → Cal.Vertex s.n) := k₁.comap _ (ext_meas B₁)
  have : IsMarkovKernel η₀ := Kernel.IsMarkovKernel.comap _ _
  have : IsMarkovKernel η₁ := Kernel.IsMarkovKernel.comap _ _
  let π₀ : Level s false 0 → (B₀ → Sph s.n) := fun q x => q x.val
  let π₁ : Level s false 0 → (B₁ → Sph s.n) := fun q x => q x.val
  have hπ₀ : Measurable π₀ := Measurable.of_eval fun x => measurable_pi_apply x.val
  have hπ₁ : Measurable π₁ := Measurable.of_eval fun x => measurable_pi_apply x.val
  have hη₀ : ∀ q, η₀ (π₀ q) = k₀ q := by
    intro q
    refine hloc 0 _ _ fun x hx => ?_
    have h : x ∈ B₀ := hx
    exact dite_eq_left h
  have hη₁ : ∀ q, η₁ (π₁ q) = k₁ q := by
    intro q
    refine hloc 1 _ _ fun x hx => ?_
    have h : x ∈ B₁ := hx
    exact dite_eq_left h
  have hpair : ∀ q, (K q).map (fun w => (z₀ w, z₁ w)) = (η₀ (π₀ q)).prod (η₁ (π₁ q)) := by
    intro q
    rw [hη₀, hη₁]
    have h := hind Finset.univ (fun a _ b _ hab => by
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hdis
      · exact hdis.symm
      · exact absurd rfl hab) q
    rw [Kernel.map_apply _ (Measurable.of_eval fun a => measurable_pi_apply a.val)] at h
    exact map_two_of_pi (X := fun a : Fin 2 => ![S, T] a → Cal.Vertex s.n) (K q)
      (fun a => κ a q) h
  have hsim := tv_le_of_simulation E.P hqm hf₀ hf₁ hπ₀ hπ₁ hz₀ hz₁ η₀ η₁ K μ hfst hjoint
    hpair (hmarg 0) (hmarg 1)
    (e₀ := ENNReal.ofReal e₁) (e₁ := ENNReal.ofReal e₂)
    (by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal herr₁)
    (by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal herr₂)
  have hmap : ∀ {Y : Type} [MeasurableSpace Y]
      (F : (referenceVertex E r hm).Array → Y), Measurable F →
      (referenceVertex E r hm).law.map F = E.P.map (fun z => F z.ω) := by
    intro Y _ F hF
    exact (congrArg (Measure.map F) hlaw.symm).trans (Measure.map_map hF hω)
  have hJ : jointTV (referenceVertex E r hm).law S T =
      Bg.tv (E.P.map (fun z => (f₀ z, f₁ z))) ((E.P.map f₀).prod (E.P.map f₁)) := by
    have hS : Measurable fun (q : (referenceVertex E r hm).Array) (x : S) => q x.val :=
      Measurable.of_eval fun x => measurable_pi_apply x.val
    have hT : Measurable fun (q : (referenceVertex E r hm).Array) (x : T) => q x.val :=
      Measurable.of_eval fun x => measurable_pi_apply x.val
    exact congrArg₂ Bg.tv (hmap _ (hS.prodMk hT))
      (congrArg₂ Measure.prod (hmap _ hS) (hmap _ hT))
  have hlam : E.P.map Run.q = torusLaw s.β (s.sideAt false (0 : Fin (s.J + 1)))
      (s.sideAt false (0 : Fin (s.J + 1))) s.n := hq
  rw [hJ]
  refine hsim.trans (le_of_eq ?_)
  rw [hlam]
  rfl

private theorem arithmetic {Cf cf Cb cb κ₀ t c C : ℝ} {l τ cS cT : ℕ} {X Y : ℝ}
    (hCf : 0 < Cf) (hCb : 0 < Cb) (ht : 0 ≤ t)
    (hc₁ : c ≤ cf / (8 * Cf)) (hc₂ : c ≤ cb * κ₀ / 16) (hC : 2 * Cf + 8 * Cb ≤ C)
    (hl : 1 ≤ l) (hτ : 1 ≤ τ) (hS : cS ≤ l * l) (hT : cT ≤ l * l)
    (hX : X ≤ 60 * l / τ) (hY : cb * κ₀ * t / 16 ≤ Y) :
    Cf * cS * Real.exp (-cf * (t / (8 * Cf))) + Cf * cT * Real.exp (-cf * (t / (8 * Cf))) +
        Cb * Real.sqrt X * Real.exp (-Y) ≤ C * (2 + (l : ℝ)) ^ 2 * Real.exp (-c * t) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have h1 : Real.exp (-cf * (t / (8 * Cf))) ≤ Real.exp (-c * t) := by
    refine Real.exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_right hc₁ ht
    have e : cf / (8 * Cf) * t = cf * (t / (8 * Cf)) := by ring
    linarith
  have h2 : Real.exp (-Y) ≤ Real.exp (-c * t) := by
    refine Real.exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_right hc₂ ht
    have e : cb * κ₀ / 16 * t = cb * κ₀ * t / 16 := by ring
    linarith
  have h3 : Real.sqrt X ≤ 8 * l := by
    refine (Real.sqrt_le_left (by positivity)).mpr (hX.trans ?_)
    refine (div_le_self (by positivity) hτ').trans ?_
    nlinarith
  have card : ∀ k : ℕ, k ≤ l * l → Cf * k * Real.exp (-cf * (t / (8 * Cf))) ≤
      Cf * (2 + (l : ℝ)) ^ 2 * Real.exp (-c * t) := by
    intro k hk
    have hk' : (k : ℝ) ≤ (l : ℝ) * l := by exact_mod_cast hk
    have hk'' : (k : ℝ) ≤ (2 + (l : ℝ)) ^ 2 := by nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk'' hCf.le) h1 (Real.exp_nonneg _)
      (by positivity)
  have main : Cb * Real.sqrt X * Real.exp (-Y) ≤
      8 * Cb * (2 + (l : ℝ)) ^ 2 * Real.exp (-c * t) := by
    have h4 : (8 : ℝ) * l ≤ 8 * (2 + (l : ℝ)) ^ 2 := by nlinarith
    have h5 : Cb * Real.sqrt X ≤ 8 * Cb * (2 + (l : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (h3.trans h4) hCb.le
      linarith
    exact mul_le_mul h5 h2 (Real.exp_nonneg _) (by positivity)
  have hfin : (2 * Cf + 8 * Cb) * (2 + (l : ℝ)) ^ 2 * Real.exp (-c * t) ≤
      C * (2 + (l : ℝ)) ^ 2 * Real.exp (-c * t) := by gcongr
  have := card cS hS
  have := card cT hT
  linarith

end SigmaModel.GapParallel

namespace SigmaModel

open Compact Stiff Cal Gap GapParallel

/-- `GapParallel` (l.gap.parallel, P2:L5787–5806) from the common coupling of the forward
simulations. -/
theorem GapParallel.proof_of (forward : CalForwardLocal.Stmt) : GapParallel.Stmt := by
  refine forLargeRules_of fun r hr => ?_
  obtain ⟨H₀, hH₀, hf⟩ := forward r hr
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨Cf, cf, hCf, hcf, hf⟩ := hf H hH
  have hn : 3 ≤ r.n := hr.1
  obtain ⟨Cb, cb, β₀, hCb, hcb, hbands⟩ := count_bound r.n hn
  set κ₀ : ℝ := (rBeta r.n H * Real.exp (r.C₁ + 2) * r.L)⁻¹ with hκ₀def
  set t₀ : ℝ := max (max 16 (8 * Cf)) (16 * (Cb / κ₀)) with ht₀def
  set c : ℝ := min (cf / (8 * Cf)) (cb * κ₀ / 16) with hcdef
  set C : ℝ := max (2 * Cf + 8 * Cb) (Real.exp (c * t₀)) with hCdef
  have hC : 0 < C := lt_max_of_lt_right (Real.exp_pos _)
  -- with `L = 0` there is no valid schedule
  by_cases hL : 0 < r.L
  swap
  · refine ⟨1, 1, max H β₀, one_pos, one_pos, le_max_left _ _, ?_⟩
    intro s hs D hsH hβ E hE
    have h1 : s.L = r.L := hE.1.2.1
    have h2 := hs.2.1
    omega
  have hκ₀ : 0 < κ₀ := by
    have : (0 : ℝ) < r.L := by exact_mod_cast hL
    exact inv_pos.mpr (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) this)
  have hc : 0 < c := lt_min (div_pos hcf (by positivity))
    (div_pos (mul_pos hcb hκ₀) (by norm_num))
  refine ⟨C, c, max H β₀, hC, hc, le_max_left _ _, ?_⟩
  intro s hs D hsH hβ E hE _ hm S T hdisj o l t hl hlw ht hsq hsep
  have hsn : s.n = r.n := hE.1.1
  have hsL : s.L = r.L := hE.1.2.1
  have hsD : s.D₀ = r.C₁ + 2 := hE.1.2.2.2.1
  have hn' : 3 ≤ s.n := by omega
  have hlawP : IsProbabilityMeasure (referenceVertex E r hm).law := by
    have : NeZero (s.sideAt false (Fin.last s.J)) := s.levelNeZero hs false (Fin.last s.J)
    have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
    rw [← vertex_marginal E r hE hm]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.comp measurable_snd).aemeasurable).2 hP
  have htriv := jointTV_trivial (referenceVertex E r hm).law S T
  -- empty windows
  by_cases hne : S = ∅ ∨ T = ∅
  · rw [htriv.1 hne]
    exact bot_le
  rw [not_or, ← ne_eq, ← ne_eq, ← Finset.nonempty_iff_ne_empty,
    ← Finset.nonempty_iff_ne_empty] at hne
  obtain ⟨hSne, hTne⟩ := hne
  -- bounded separation
  by_cases hbig : t₀ ≤ t
  swap
  · refine htriv.2.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Real.exp (c * t) ≤ C :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hbig) hc.le)).trans
        (le_max_right _ _)
    have h3 : (1 : ℝ) ≤ (2 + (l : ℝ)) ^ 2 := by
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      nlinarith
    calc (1 : ℝ) = Real.exp (c * t) * 1 * Real.exp (-c * t) := by
          rw [mul_one, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      _ ≤ C * (2 + (l : ℝ)) ^ 2 * Real.exp (-c * t) := by gcongr
  have ht16 : 16 ≤ t := by
    have : (16 : ℝ) ≤ t := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hbig
    exact_mod_cast this
  have htCf : 8 * Cf ≤ t := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hbig
  have htCb : 16 * (Cb / κ₀) ≤ t := (le_max_right _ _).trans hbig
  have htl : t ≤ l := le_of_separated hsep hSne hTne o hsq
  set tf : ℝ := t / (8 * Cf) with htf
  have htf1 : 1 ≤ tf := (one_le_div (by positivity)).mpr htCf
  set ρ : ℕ := ⌈Cf * tf⌉₊ with hρdef
  have hρt : 4 * ρ ≤ t := by
    have e : Cf * tf = (t : ℝ) / 8 := by
      rw [htf]
      field_simp
    have h1 : (ρ : ℝ) < (t : ℝ) / 8 + 1 := by
      rw [hρdef, e]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (16 : ℝ) ≤ t := by exact_mod_cast ht16
    have h3 : (4 : ℝ) * ρ ≤ t := by linarith
    exact_mod_cast h3
  have : NeZero (s.sideAt false (0 : Fin (s.J + 1))) := s.levelNeZero hs false 0
  obtain ⟨hN, hb, o', hsq'⟩ :=
    retained_bands s hs S T hSne hTne o t l ρ ht16 htl hρt hsq hsep
  set s₀ := s.mesh * (t / 8) * s.L ^ s.J with hs₀
  have hK : 0 < s.mesh := hs.2.2.2.1
  have hLs : 0 < s.L := by omega
  have hτ : 1 ≤ t / 8 := by omega
  have hs₀1 : 1 ≤ s₀ :=
    Nat.mul_pos (Nat.mul_pos hK hτ) (Nat.pow_pos hLs)
  have hdis := GapPairsFail.disjoint_of_bands hs₀1 hb
  obtain ⟨κ, K, μ, hκ, hK', hμ, hfst, hjoint, -, hloc, hind, hlast⟩ :=
    hf s hs D hsH false E hE 2 ![S, T] tf htf1
  have hmain := jointTV_le_retained E r hE hn' hm S T ρ
    (Cf * S.card * Real.exp (-cf * tf)) (Cf * T.card * Real.exp (-cf * tf))
    hdis κ K μ hκ hK' hμ hfst hjoint hloc hind
    (fun a => (hlast a).1) (hlast 0).2 (hlast 1).2
  -- the scale
  have hrβ : 0 < rBeta s.n s.β := Real.exp_pos _
  have hscale : κ₀ * rBeta s.n s.β ≤ (s.L : ℝ) ^ s.J := by
    have h := scale_le s hs
    rw [hsD, hsH, hsL, hsn] at h
    rw [hsn, hsL, hκ₀def, inv_mul_eq_div]
    exact h
  have hs₀r : ((t / 8 : ℕ) : ℝ) * κ₀ * rBeta s.n s.β ≤ s₀ := by
    have h1 : (s.L : ℝ) ^ s.J ≤ (s.mesh : ℝ) * (s.L : ℝ) ^ s.J :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hK)
    have h2 := mul_le_mul_of_nonneg_left (hscale.trans h1)
      (Nat.cast_nonneg (α := ℝ) (t / 8))
    rw [hs₀]
    push_cast
    linarith
  have hτ16 : (t : ℝ) / 16 ≤ ((t / 8 : ℕ) : ℝ) := by
    have h : t ≤ 16 * (t / 8) := by omega
    have h' : (t : ℝ) ≤ 16 * ((t / 8 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hCbs : Cb * rBeta s.n s.β ≤ s₀ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hrβ.le) hs₀r
    have h1 : Cb / κ₀ ≤ ((t / 8 : ℕ) : ℝ) := by linarith
    exact (div_le_iff₀ hκ₀).mp h1
  have hsb : s₀ ≤ 10 * s.mesh * l * s.L ^ s.J := by
    refine Nat.mul_le_mul_right _ ?_
    rw [mul_comm 10, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hR3 : 3 ≤ s.sideAt false (0 : Fin (s.J + 1)) :=
    hs.2.2.2.2.2.2.2.2.1 false 0 (Nat.zero_le _)
  have hcount := hbands s.n hsn s.β ((le_max_right _ _).trans hβ) _ s₀
    (10 * s.mesh * l * s.L ^ s.J) hR3 hN hCbs hsb o' _ _ hsq' hb
  refine hmain.trans ((add_le_add le_rfl hcount).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ∀ A : Finset (Site (referenceVertex E r hm).w (referenceVertex E r hm).w),
      A ⊆ square o l → A.card ≤ l * l := by
    intro A hA
    refine (Finset.card_le_card hA).trans (Finset.card_image_le.trans ?_)
    simp
  refine arithmetic (κ₀ := κ₀) (l := l) (τ := t / 8) hCf hCb (Nat.cast_nonneg _)
    (min_le_left _ _) (min_le_right _ _) (le_max_left _ _) hl hτ
    (hcard S (Finset.union_subset_left hsq)) (hcard T (Finset.union_subset_right hsq)) ?_ ?_
  · refine le_of_eq ?_
    have h1 : (s.mesh : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have h2 : (s.L : ℝ) ^ s.J ≠ 0 := pow_ne_zero _ (by exact_mod_cast hLs.ne')
    have h3 : ((t / 8 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < t / 8 := hτ
      exact_mod_cast this.ne'
    rw [hs₀]
    push_cast [Nat.cast_mul]
    field_simp
    ring
  · rw [le_div_iff₀ hrβ, show cb * κ₀ * (t : ℝ) / 16 * rBeta s.n s.β =
      cb * ((t : ℝ) / 16 * κ₀ * rBeta s.n s.β) by ring]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hs₀r) hcb.le
    gcongr

end SigmaModel
