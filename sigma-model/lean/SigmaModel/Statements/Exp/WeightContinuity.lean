module

public import SigmaModel.Statements.Exp.Main
public import SigmaModel.Defs.Step.Over
public import SigmaModel.Statements.Obs.Assembly

/-! # p.count.rotation/continuity (L7073–L7092) -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- Two data for one step: the same grid, scales, symmetries, level and strength, and kernels, roots
and polynomials which differ by at most `t` (L7073-L7078). -/
structure StepData.IsNear (X X' : StepData) (a : ℝ) (σ : ℕ → ℕ → ℝ) (t : ℝ) : Prop where
  same : X' = { X with O := X'.O, S := X'.S, poly := X'.poly }
  ops : X.O.DistLe X'.O X.g a t
  root : ∃ (ε ε' : ℕ → EdgeCoef) (c₀ d R : ℝ), X.S = StepGeometry.ofRoots c₀ d R ε ∧
    X'.S = StepGeometry.ofRoots c₀ d R ε' ∧
    ∀ i ∈ ({X.lvl, X.lvl + 1} : Set ℕ), (ε i).DistLe (ε' i) a t
  poly : CoefBound (X.poly - X'.poly) σ t

/-- Use the law and the draws of `Y` with the factors of `X` (L7080–L7092).
Both sets of free variables are indexed by finite sets of sites of the selection. -/
noncomputable def StepOn.weightWith {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X Y : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (V : Config G' n) : 𝕜 :=
  open Classical in
  let B := Bg.Polymer.supportUnion Y.supp C
  if Y.GoodOutput C V then
    ∑ σ : Y.drawn B (patternOf C) → Option Y.g.block,
      ∫ η, ∫ Z, X.integrand B C V (Y.choice B (patternOf C) σ)
        (Y.sample B (patternOf C) V η Z) ∂Y.noise n B (patternOf C)
          ∂productUnif (Y.fixed B (patternOf C)) n
  else 0

/-- The comparison uses signed values at marked outputs and smooth jets elsewhere.
The finite union of supports determines the jet test anchors (L7087–L7092). -/
def SelectionDifferenceLe {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (Y : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (f g : Config G' n → 𝕜) (τ : ℝ) : Prop :=
  ((∀ l ∈ C, l.outs = ∅) → ∀ o ∈ Bg.Polymer.supportUnion Y.supp C,
    Y.T'.SmoothLe 7 Y.u' o (Y.selections.graph Y.T' C) (fun V => f V - g V) τ) ∧
  ∀ V, ‖f V - g V‖ ≤ τ

/-- The uniformity needed for the two changes in the selection integral (L7055–L7059).
The tolerance and the fixed selection precede the input distance. No global finiteness
of the carriers is needed. -/
def WeightContinuityEstimate
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → StepOn 𝕜 n G G' → Finset (StepLabel G G') → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ∃ (L₀ : ℕ) (P₀ : ℝ), ∀ L : ℕ, L₀ ≤ L → ∀ (σ : ℕ → ℕ → ℝ) (U a : ℝ), 0 < a →
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ W : ℝ, W₀ ≤ W → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ Kc : ℝ, K₀ ≤ Kc →
    ∃ K₀' : ℝ, 1 ≤ K₀' ∧ ∀ K : ℝ, K₀' ≤ K →
    ∀ P : ℝ, P₀ ≤ P → ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, 1 ≤ k →
    ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (g : StepGrid) (T : Periods G) (T' : Periods G') (C : Finset (StepLabel G G')),
    ∀ τ : ℝ, 0 < τ →
    ∃ t : ℝ, 0 < t ∧ ∀ X X' : StepData, X.g = g → X.IsRegular Cl n L σ U W Kc P H k →
      X'.IsRegular Cl n L σ U W Kc P H k → X.IsNear X' a σ t →
    ∀ (𝕜 : Type) [RCLike 𝕜] (F : TermFamily 𝕜 n G) (Kf : WeightFamily 𝕜 n G) (δ κ : ℝ),
      let Y : StepOn 𝕜 n G G' := ⟨X, T, T', F, Kf⟩
      let Y' : StepOn 𝕜 n G G' := ⟨X', T, T', F, Kf⟩
      Y.IsRegular 8 K δ κ true → Y'.IsRegular 8 K δ κ true → Y.ValidSel C →
      Q Y Y' C τ

/-- Absolute integrability in the mixed selection integral (L7080–L7092).
The walk and resolvent majorants must hold for the factors at the other sampling law. -/
def StepOn.WeightWithIntegrable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X Y : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) : Prop :=
  ∀ V, Y.GoodOutput C V →
    let B := Bg.Polymer.supportUnion Y.supp C
    let m := StepOn.patternOf C
    ∀ σ : Y.drawn B m → Option Y.g.block,
      Integrable
        (fun p : Config (Y.fixed B m) n × (Y.free B m × Fin n → ℝ) =>
          X.integrand B C V (Y.choice B m σ) (Y.sample B m V p.1 p.2))
        ((productUnif (Y.fixed B m) n).prod (Y.noise n B m))

/-- Shared mixed-domain estimate for both changes of the selection weight (L7080–L7092). -/
def WeightMixedDomain.Stmt : Prop :=
  WeightContinuityEstimate fun X Y C _ => X.WeightWithIntegrable Y C

/-- Change the sampling law at fixed factors (L7073, L7080–L7092).
Control the covariance, centres and window inverses at fixed lifted positions. Use the
joint marginal density at fixed physical arguments for the bounded measurable multipliers.
Use the eighth derivative for changes of smooth arguments.
The relative-density estimates give integrability and common Gaussian tails. -/
def WeightLawContinuity.Stmt : Prop :=
  WeightContinuityEstimate fun X Y C τ =>
    X.WeightWithIntegrable Y C →
    SelectionDifferenceLe X C (X.selections.weight C) (X.weightWith Y C) τ

/-- Change the factors at fixed sampling law (L7073–L7078).
Keep the same sampled spins, geometry, marks and signed physical-spin weights.
Compare the data-dependent factors with their jets on the cutoff extension.
The product and window estimates give integrable derivative majorants. -/
def WeightFactorContinuity.Stmt : Prop :=
  WeightContinuityEstimate fun X Y C τ =>
    X.WeightWithIntegrable Y C →
    SelectionDifferenceLe X C (X.weightWith Y C) (Y.selections.weight C) τ

/-- Continuity of the selection weights (L7055–L7059, L7073–L7092), on a torus or
the plane. Validity fixes all local tests. The empty selection has weight one. -/
def WeightContinuity.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ∃ (L₀ : ℕ) (P₀ : ℝ), ∀ L : ℕ, L₀ ≤ L → ∀ (σ : ℕ → ℕ → ℝ) (U a : ℝ), 0 < a →
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ W : ℝ, W₀ ≤ W → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ Kc : ℝ, K₀ ≤ Kc →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ P : ℝ, P₀ ≤ P → ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, 1 ≤ k →
    ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (g : StepGrid) (T : Periods G) (T' : Periods G') (C : Finset (StepLabel G G')),
    ∀ τ : ℝ, 0 < τ →
    ∃ t : ℝ, 0 < t ∧ ∀ X X' : StepData, X.g = g → X.IsRegular Cl n L σ U W Kc P H k →
      X'.IsRegular Cl n L σ U W Kc P H k → X.IsNear X' a σ t →
    ∀ (𝕜 : Type) [RCLike 𝕜] (F : TermFamily 𝕜 n G) (Kf : WeightFamily 𝕜 n G) (δ κ : ℝ),
      let Y : StepOn 𝕜 n G G' := ⟨X, T, T', F, Kf⟩
      let Y' : StepOn 𝕜 n G G' := ⟨X', T, T', F, Kf⟩
      Y.IsRegular 8 K δ κ true → Y'.IsRegular 8 K δ κ true → Y.ValidSel C →
      ((∀ l ∈ C, l.outs = ∅) → ∀ o ∈ Bg.Polymer.supportUnion Y.supp C,
        T'.JetLe 7 X.u' o (Y.selections.graph T' C)
          (fun V => Y.selections.weight C V - Y'.selections.weight C V) τ) ∧
      ∀ V, ‖Y.selections.weight C V - Y'.selections.weight C V‖ ≤ τ

private theorem selectionSmooth_add {𝕜 : Type} [RCLike 𝕜] {G : Type} [AddCommGroup G]
    {n : ℕ} {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {f g : Config G n → 𝕜} {a b : ℝ} (hf : T.SmoothLe 7 u o E f a)
    (hg : T.SmoothLe 7 u o E g b) : T.JetLe 7 u o E (f + g) (a + b) := by
  obtain ⟨s, hs, hsf⟩ := hf.2
  obtain ⟨t, ht, htg⟩ := hg.2
  refine ⟨fun m => s m + t m, by rw [Finset.sum_add_distrib]; exact add_le_add hs ht,
    fun m hm q hq A hA => ?_⟩
  have hm' : (m : WithTop ℕ∞) ≤ 7 := by exact_mod_cast hm
  have h := iteratedFDeriv_add_apply ((hf.1 q hq m A).of_le hm') ((hg.1 q hq m A).of_le hm')
  change ‖iteratedFDeriv ℝ m ((fun z => f (rotateSpins A z q)) +
    fun z => g (rotateSpins A z q)) 0 _‖ ≤ _
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hsf m hm q hq A hA) (htg m hm q hq A hA))

/-- The law and factor comparisons use common cutoff constants. -/
theorem weightContinuity (hMixed : WeightMixedDomain.Stmt) (hLaw : WeightLawContinuity.Stmt)
    (hFactor : WeightFactorContinuity.Stmt) :
    WeightContinuity.Stmt := by
  intro n Cl hn hCl
  obtain ⟨L₁, P₁, hLaw⟩ := hLaw n Cl hn hCl
  obtain ⟨L₂, P₂, hFactor⟩ := hFactor n Cl hn hCl
  obtain ⟨L₃, P₃, hMixed⟩ := hMixed n Cl hn hCl
  refine ⟨max (max L₁ L₂) L₃, max (max P₁ P₂) P₃, fun L hL σ U a ha => ?_⟩
  obtain ⟨W₁, hW₁, hLaw⟩ := hLaw L ((le_max_left ..).trans ((le_max_left ..).trans hL)) σ U a ha
  obtain ⟨W₂, _, hFactor⟩ :=
    hFactor L ((le_max_right ..).trans ((le_max_left ..).trans hL)) σ U a ha
  obtain ⟨W₃, _, hMixed⟩ := hMixed L ((le_max_right ..).trans hL) σ U a ha
  refine ⟨max (max W₁ W₂) W₃, hW₁.trans ((le_max_left ..).trans (le_max_left ..)), fun W hW => ?_⟩
  obtain ⟨K₁, hK₁, hLaw⟩ := hLaw W ((le_max_left ..).trans ((le_max_left ..).trans hW))
  obtain ⟨K₂, _, hFactor⟩ := hFactor W ((le_max_right ..).trans ((le_max_left ..).trans hW))
  obtain ⟨K₃, _, hMixed⟩ := hMixed W ((le_max_right ..).trans hW)
  refine ⟨max (max K₁ K₂) K₃, hK₁.trans ((le_max_left ..).trans (le_max_left ..)), fun Kc hKc => ?_⟩
  obtain ⟨J₁, hJ₁, hLaw⟩ := hLaw Kc ((le_max_left ..).trans ((le_max_left ..).trans hKc))
  obtain ⟨J₂, _, hFactor⟩ := hFactor Kc ((le_max_right ..).trans ((le_max_left ..).trans hKc))
  obtain ⟨J₃, _, hMixed⟩ := hMixed Kc ((le_max_right ..).trans hKc)
  let K := max (max J₁ J₂) J₃
  refine ⟨K, hJ₁.trans ((le_max_left ..).trans (le_max_left ..)), fun P hP => ?_⟩
  obtain ⟨H₁, hH₁, hLaw⟩ := hLaw K ((le_max_left ..).trans (le_max_left ..)) P
      ((le_max_left ..).trans ((le_max_left ..).trans hP))
  obtain ⟨H₂, _, hFactor⟩ := hFactor K ((le_max_right ..).trans (le_max_left ..)) P
      ((le_max_right ..).trans ((le_max_left ..).trans hP))
  obtain ⟨H₃, _, hMixed⟩ := hMixed K (le_max_right ..) P ((le_max_right ..).trans hP)
  refine ⟨max (max H₁ H₂) H₃, hH₁.trans_le ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro H hH k hk G G' _ _ g T T' C τ hτ
  obtain ⟨t₁, ht₁, hLaw⟩ :=
    hLaw H ((le_max_left ..).trans ((le_max_left ..).trans hH)) k hk G G' g T T' C
      (τ / 2) (by positivity)
  obtain ⟨t₂, ht₂, hFactor⟩ :=
    hFactor H ((le_max_right ..).trans ((le_max_left ..).trans hH)) k hk G G' g T T' C
      (τ / 2) (by positivity)
  obtain ⟨t₃, ht₃, hMixed⟩ :=
    hMixed H ((le_max_right ..).trans hH) k hk G G' g T T' C τ hτ
  refine ⟨min (min t₁ t₂) t₃, lt_min (lt_min ht₁ ht₂) ht₃, ?_⟩
  intro X X' hg hx hx' hnear 𝕜 _ F Kf δ κ Y Y' hy hy' hv
  have weaken {t : ℝ} (ht : min (min t₁ t₂) t₃ ≤ t) : X.IsNear X' a σ t := by
    obtain ⟨hs, ho, ⟨r, r', c, d, R, hS, hS', hr⟩, hp⟩ := hnear
    refine ⟨hs, ?_, ⟨r, r', c, d, R, hS, hS', fun i hi A => (hr i hi A).trans ht⟩,
      fun ij hij => ⟨(hp ij hij).1, fun A => ((hp ij hij).2 A).trans ht⟩⟩
    exact ⟨kernelLe_mono (fun _ _ => euclNorm_nonneg _) le_rfl ht ht ho.cov,
      kernelLe_mono (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        le_rfl ht ht ho.pred,
      kernelLe_mono (fun x _ => by
        rcases x with x | x
        · exact Real.sqrt_nonneg _
        · exact euclNorm_nonneg _) le_rfl ht ht ho.isoM,
      kernelLe_mono (fun _ _ => euclNorm_nonneg _) le_rfl ht ht ho.isoN⟩
  have hM := hMixed X X' hg hx hx' (weaken (min_le_right ..)) 𝕜 F Kf δ κ hy hy' hv
  have h₁ := hLaw X X' hg hx hx' (weaken ((min_le_left ..).trans (min_le_left ..)))
    𝕜 F Kf δ κ hy hy' hv hM
  have h₂ := hFactor X X' hg hx hx' (weaken ((min_le_left ..).trans (min_le_right ..)))
    𝕜 F Kf δ κ hy hy' hv hM
  have heq : (fun V => Y.selections.weight C V - Y'.selections.weight C V) =
      (fun V => Y.selections.weight C V - Y.weightWith Y' C V) +
      (fun V => Y.weightWith Y' C V - Y'.selections.weight C V) := by
    funext V
    simp only [Pi.add_apply]
    abel
  refine ⟨fun h o ho => ?_, fun V => ?_⟩
  · rw [heq, ← add_halves τ]
    exact selectionSmooth_add (h₁.1 h o ho) (h₂.1 h o ho)
  · rw [congrFun heq V, Pi.add_apply, ← add_halves τ]
    exact (norm_add_le _ _).trans (add_le_add (h₁.2 V) (h₂.2 V))

end SigmaModel
