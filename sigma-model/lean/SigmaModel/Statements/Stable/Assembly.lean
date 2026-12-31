module

public import SigmaModel.Statements.Stable.Collision
public import SigmaModel.Statements.Stable.Cone
public import SigmaModel.Statements.Stable.Comparison
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Assembly of the stable graph theorem and the polynomial comparison

Nodes t.mass.graph (L6400–L6407, L6409–L6498) and p.mass.comparison (L6502–L6555).
-/

@[expose] public section

open Filter MvPolynomial Set Topology

namespace SigmaModel

/-- The complex tube over the open cone is open. -/
theorem isOpen_rotorTube (V : Type) [Fintype V] (d : ℕ) :
    IsOpen (rotorTube V d) := by
  have h : rotorTube V d =
      ⋂ i : V, ({z | 0 < (z (i, 0)).im} ∩
        {z | ∑ j : Fin d, (z (i, j.succ)).im ^ 2 < (z (i, 0)).im ^ 2}) := by
    ext z
    simp [rotorTube]
  rw [h]
  refine isOpen_iInter_of_finite fun i => (isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_) <;>
    fun_prop

/-- The complex evaluation of a real polynomial in the fields is entire. -/
theorem differentiable_rotorPoly_aeval {V : Type} [Fintype V] {d : ℕ}
    (p : RotorPoly V d) : Differentiable ℂ (fun z : V × Fin (d + 1) → ℂ => aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.fun_mul (differentiable_apply i)

/-- A nonzero real polynomial in the fields has a complex point where it does not vanish. -/
theorem exists_rotorPoly_aeval_ne_zero {V : Type} {d : ℕ} {p : RotorPoly V d} (hp : p ≠ 0) :
    ∃ z : V × Fin (d + 1) → ℂ, aeval z p ≠ 0 := by
  by_contra! hz
  have h : MvPolynomial.map (algebraMap ℝ ℂ) p = 0 := by
    apply MvPolynomial.funext
    intro z
    simpa [eval_map, ← aeval_def] using hz z
  apply hp
  apply MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℝ ℂ)
  simpa using h

private theorem leading_ne_zero {V : Type} [Fintype V] {d : ℕ}
    {N : V → ℕ} {p : RotorPoly V d} (h : p.HasRotorLeading N) : p ≠ 0 := by
  obtain ⟨_, c, hc, hpc⟩ := h
  have htop : eval (rotorAxis V d) (rotorTop N) = 1 := by
    simp [rotorTop, lorentzSquare, lorentzPair, rotorAxis]
  intro hp
  have he := congrArg (eval (rotorAxis V d)) hpc
  simp [hp, htop, Ne.symm hc] at he

private theorem deformation_stable_limit (hh : Bg.HurwitzTube.Stmt.{0,0})
    (hcont : RotorDeformationContinuous.Stmt) (hlead : RotorDeformationLeading.Stmt)
    {I V : Type} [Fintype V] {d : ℕ} {g : SpinGraph V} {N : V → ℕ}
    (hN : ∀ i, 0 < N i) {l : Filter I} [l.NeBot] {p : ℝ × ℝ}
    (u : I → ℝ × ℝ) (hu : Tendsto u l (𝓝 p))
    (hs : ∀ᶠ i in l, (g.deformation (d := d) N (u i).1 (u i).2).Stable) :
    (g.deformation (d := d) N p.1 p.2).Stable := by
  apply hh (l := l) (rotorTube V d) (isOpen_rotorTube V d)
    (fun i z => aeval z (g.deformation (d := d) N (u i).1 (u i).2))
    (fun z => aeval z (g.deformation (d := d) N p.1 p.2))
    (fun i => differentiable_rotorPoly_aeval _) _ hs
    (exists_rotorPoly_aeval_ne_zero (leading_ne_zero (hlead d V g N p.1 p.2 hN)))
  intro U hU x
  obtain ⟨s, hs, h⟩ := hcont d V g N p U hU x
  exact ⟨s, hs, hu.eventually h⟩

private theorem deformation_closed (hh : Bg.HurwitzTube.Stmt.{0,0})
    (hcont : RotorDeformationContinuous.Stmt) (hlead : RotorDeformationLeading.Stmt)
    {V : Type} [Fintype V] {d : ℕ} (g : SpinGraph V) (N : V → ℕ)
    (hN : ∀ i, 0 < N i) (δ : ℝ) :
    IsClosed {t : ℝ | (g.deformation (d := d) N δ t).Stable} := by
  let S : Set ℝ := {t | (g.deformation (d := d) N δ t).Stable}
  change IsClosed S
  rw [isClosed_iff_clusterPt]
  intro t ht
  have hne : (𝓝[S] t).NeBot := ht
  have hu : Tendsto (fun s : ℝ => (δ, s)) (𝓝[S] t) (𝓝 (δ, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ s in 𝓝[S] t, (g.deformation (d := d) N δ s).Stable := self_mem_nhdsWithin
  have h := deformation_stable_limit hh hcont hlead (d := d) (g := g) (N := N)
    hN (l := 𝓝[S] t) (p := (δ, t)) (fun s : ℝ => (δ, s)) hu hs
  exact h

private theorem deformation_relatively_open
    (hcollision : RotorCollision.Stmt) (hundo : RotorUndoDeformation.Stmt)
    (htranslate : RotorTranslateLimit.Stmt)
    (hshift : RotorLimitProductEquation.Stmt) (hpde : RotorPDE.Stmt)
    (hquad : RotorCollisionQuadratic.Stmt) (hwave : RotorWaveNonnegative.Stmt)
    (hlower : RotorCollisionLowerBound.Stmt)
    {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (g : SpinGraph V)
    (hg : g.Ferromagnetic) (N : V → ℕ) (hN : ∀ i, 0 < N i)
    (hweight : ∀ i, g.incidentWeight i / 2 ≤ (N i : ℝ)) (δ t : ℝ)
    (hδ : 0 < δ) (ht : t ∈ Icc (0 : ℝ) 1) (hst : (g.deformation (d := d) N δ t).Stable) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, (g.deformation (d := d) N δ s).Stable := by
  by_contra hbad
  obtain ⟨F, x, c, hFne, hF, h0, hD, hconvF⟩ :=
    hcollision d V g N hN δ t hδ ht hst hbad
  obtain ⟨P, hP, hFP, hconv⟩ := hundo d V g N δ t F x c hFne hconvF
  obtain ⟨a, hEuler⟩ := hshift d V N P hN (htranslate d V N hN x c P hP hconv)
  have hEq := hpde d V g N δ t P a hEuler
  dsimp only at hEq
  rw [← hFP] at hEq
  obtain ⟨G, hG, hOp⟩ := hquad d V g N δ t F a P.totalDegree hF h0 hD hEq
  have hbound := hlower d V g hg N δ t ht hweight G hG.1 hG.2.1
    (fun i => hwave d V G hG {i}) (fun e _ => hwave d V G hG {e.1, e.2})
  rw [hOp, map_zero] at hbound
  exact (not_le_of_gt (mul_pos (by norm_num : 0 < (2 : ℝ)) hδ)) hbound

private theorem mem_at_one {S : Set ℝ} (hclosed : IsClosed S)
    (hopen : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ S → ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, s ∈ S)
    (hstart : 0 ∈ S) : 1 ∈ S := by
  let J := Icc (0 : ℝ) 1
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hclopen : IsClopen (Subtype.val ⁻¹' S : Set J) := by
    refine ⟨hclosed.preimage continuous_subtype_val, isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    have hu : Tendsto (fun s : J => (s : ℝ)) (𝓝 t) (𝓝[J] (t : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuous_subtype_val.continuousAt (Eventually.of_forall Subtype.property)
    exact hu.eventually (hopen t t.property ht)
  have hall := hclopen.eq_univ ⟨⟨0, by simp [J]⟩, hstart⟩
  have h1 : (⟨1, by simp [J]⟩ : J) ∈ (Subtype.val ⁻¹' S : Set J) := hall ▸ mem_univ _
  exact h1

/-- The stable part of t.mass.graph, from the initial, collision and continuity statements. -/
theorem assembleRotorPolynomialStability
    (hh : Bg.HurwitzTube.Stmt.{0,0}) (hinit : RotorInitialRoots.Stmt)
    (hheat : RotorAxisHeat.Stmt) (hline : RotorAxisStable.Stmt)
    (hlead : RotorDeformationLeading.Stmt) (hcont : RotorDeformationContinuous.Stmt)
    (hcollision : RotorCollision.Stmt) (hundo : RotorUndoDeformation.Stmt)
    (htranslate : RotorTranslateLimit.Stmt)
    (hshift : RotorLimitProductEquation.Stmt) (hpde : RotorPDE.Stmt)
    (hquad : RotorCollisionQuadratic.Stmt) (hwave : RotorWaveNonnegative.Stmt)
    (hlower : RotorCollisionLowerBound.Stmt) (heven : RotorDeformationEven.Stmt) :
    RotorPolynomialStability.Stmt := by
  intro d hd V instV instDec g hg N hN hweight
  refine ⟨?_, heven d V g N 0 1⟩
  have hreg : ∀ δ : ℝ, 0 < δ → (g.deformation (d := d) N δ 1).Stable := by
    intro δ hδ
    let S : Set ℝ := {t | (g.deformation (d := d) N δ t).Stable}
    have hclosed : IsClosed S := deformation_closed (d := d) hh hcont hlead g N hN δ
    have hopen : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ S → ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, s ∈ S :=
      fun t ht hst => deformation_relatively_open hcollision hundo htranslate hshift hpde hquad
        hwave hlower (d := d) g hg N hN hweight δ t hδ ht hst
    have hstart : (0 : ℝ) ∈ S := by
      apply hline d V _ N (hlead d V g N δ 0 hN)
      simpa only [SpinGraph.deformation, SpinGraph.deformationOp, zero_smul, add_zero] using
        hheat d V (rotorProduct (d := d) N) δ hδ.le (hinit d V N hN)
    exact mem_at_one hclosed hopen hstart
  have hu : Tendsto (fun δ : ℝ => (δ, (1 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 (0, 1)) :=
    (continuous_id.prodMk continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (g.deformation (d := d) N δ 1).Stable :=
    eventually_nhdsWithin_of_forall fun δ hδ => hreg δ hδ
  exact deformation_stable_limit hh hcont hlead (d := d) (g := g) (N := N) hN
    (p := (0, 1)) (fun δ : ℝ => (δ, 1)) hu hs

/-- Stability of the limiting transform in t.mass.graph. -/
theorem assembleRotorTransformLimit
    (hh : Bg.HurwitzTube.Stmt.{0,0}) (hstable : RotorPolynomialStability.Stmt)
    (hconv : RotorTransformConvergence.Stmt) (hanalytic : RotorTransformAnalytic.Stmt) :
    RotorTransformLimit.Stmt := by
  intro d hd V instV instDec g hg
  have hlim := hconv d hd V g hg
  obtain ⟨_, _, hpos⟩ := hanalytic d V g
  have hzero : g.transform (0 : V × Fin (d + 1) → ℂ) ≠ 0 := by
    intro h
    simp [h] at hpos
  have hne : ∀ᶠ N : V → ℕ in atTop, (g.deformation (d := d) N 0 1).Stable := by
    let cutoff (i : V) := ⌈g.incidentWeight i / 2⌉₊ + 1
    filter_upwards [eventually_ge_atTop cutoff] with N hN
    refine (hstable d hd V g hg N (fun i => ?_) (fun i => ?_)).1
    · exact (Nat.succ_pos _).trans_le (hN i)
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (hN i)))
  have hs : RotorStable (g.transform (d := d)) :=
    hh (rotorTube V d) (isOpen_rotorTube V d) _
      (g.transform (d := d)) (fun _ => differentiable_rotorPoly_aeval _) hlim hne ⟨0, hzero⟩
  exact ⟨hlim, hs, fun z hz => div_ne_zero (hs z hz) hzero⟩

/-- t.mass.graph in full, with the two implications for real-axis roots. -/
theorem assembleRotorGraph (hstable : RotorPolynomialStability.Stmt)
    (hlimit : RotorTransformLimit.Stmt) (hforward : RotorStableAxis.Stmt)
    (hbackward : RotorAxisStable.Stmt) (hnormalize : RotorTransformNormalization.Stmt) :
    RotorGraph.Stmt :=
  ⟨hstable, hlimit, ⟨hforward, hbackward⟩, hnormalize⟩

/-- p.mass.comparison from the graph approximation, derivative bounds and cumulant expansion. -/
theorem assemblePolynomialComparison
    (hstable : RotorPolynomialStability.Stmt) (hlimit : RotorTransformLimit.Stmt)
    (hnormalize : RotorTransformNormalization.Stmt) (hrestrict : RotorRestrictFields.Stmt)
    (hside : RotorLogOneSide.Stmt) (hpoly : RotorLogPolynomialBounds.Stmt)
    (hmixed : RotorMixedDerivatives.Stmt) (hdirectional : RotorDirectionalCumulants.Stmt)
    (hcoordinate : RotorCoordinateCumulants.Stmt) (hmonomial : RotorMonomialCovariance.Stmt)
    (hreduction : RotorPolynomialReduction.Stmt) (hnonnegative : RotorCorrelationNonnegative.Stmt)
    (hsphere : Bg.SphereUniform.Stmt) (hderivative : Bg.JointCumulantDerivative.Stmt.{0,0})
    (hmultilinear : Bg.JointCumulantLinearCombination.Stmt.{0,0,0,0})
    (hnorm : Bg.NormEquiv.Stmt) (hpartition : Bg.LeonovShiryaev.Stmt.{0,0}) :
    PolynomialComparison.Stmt := by
  intro m
  have hm : 0 < m + 1 := Nat.succ_pos m
  obtain ⟨C, hC, hCbound⟩ := hmixed hside hpoly (m + 1) hm
  have hdirs := hdirectional (hrestrict hstable hlimit hnormalize)
    hderivative hsphere hnonnegative (m + 1) C hm hC hCbound
  obtain ⟨K, hK, hKbound⟩ := hcoordinate hmultilinear hnorm (m + 1) C hm hC hdirs
  obtain ⟨M, hM, hMbound⟩ := hmonomial hpartition hnonnegative (m + 1) K hm hK hKbound
  refine ⟨M, hM, ?_⟩
  intro n hn V instV instDec g hg A B hAB 𝕜 inst𝕜 p q hp hq
  exact hreduction (m + 1) M hM hMbound n hn V g hg A B hAB 𝕜 p q
    (hp.trans (Nat.le_succ m)) (hq.trans (Nat.le_succ m))

end SigmaModel
