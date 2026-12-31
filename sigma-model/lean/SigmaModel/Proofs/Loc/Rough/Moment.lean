module

public import SigmaModel.Statements.Loc.Bonds
import SigmaModel.Proofs.Loc.Rough.Budgets
import SigmaModel.Proofs.Loc.Rough.Cap
import SigmaModel.Proofs.Loc.Rough.Energy
import SigmaModel.Proofs.Loc.Rough.Polynomial
import SigmaModel.Proofs.Loc.Rough.Scales
import SigmaModel.Proofs.Drift.FiniteSide.Alignment
import SigmaModel.Proofs.Loc.PrefixExtension.BareDensity
import SigmaModel.Proofs.Loc.PrefixExtension.Closed.LocDensityIdentity

/-! `LocRoughMoment.Stmt` (L2767, L2789–L2797). -/

public section

namespace SigmaModel

open MeasureTheory LocRough
open scoped ENNReal

open Classical in
private theorem exponent_parts {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (b u : ℝ) (F : TermFamily ℝ n G)
    (q : Config G n) :
    locExponent T K i b u F false 0 q q = (-b) * T.energy K.geom i u q -
      T.polySum K.sym (K.poly i) b u q -
      (∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0) := by
  classical
  unfold locExponent Periods.energy surrogate Periods.polySum
  simp only [Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, false_implies, and_true,
    ite_false, mul_ite, mul_zero]

private noncomputable def roughBudget (C : ℝ) : ℝ := 2 + C ^ 2 + 640 * C

private theorem observed_exponent_bounds {G : Type} [AddCommGroup G] [Fintype G]
    {n L : ℕ} [NeZero L] (T : Periods G) (K : StepRules) (i : ℕ)
    {φ : ℝ → ℝ} {C b u δ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hv : K.geom.IsValid φ L C) (hc : K.geom.c₀ ≤ 1)
    (hp : CoefBound (K.poly i) σ C)
    (hb : 1 ≤ b) (hu : (2 * b)⁻¹ ≤ u) (hu₁ : u ≤ 1) (hu₄ : b * u ^ 4 ≤ 2)
    {F : TermFamily ℝ n G} {M : ℕ} (hF : F.IsRegular T 8 M u 64 δ) (hδ : δ ≤ 1)
    (q : Config G n) :
    let E := locExponent T K i b u F false 0 q q
    E + b * (∑ e : EdgeOf G, surrogate K.geom.c₀ K.geom.dStar u ‖T.diff q e‖) ≤
        (640 * C + 1) * Fintype.card G ∧
      ((∀ e, ‖T.diff q e‖ ≤ (2 * b)⁻¹) → -roughBudget C * Fintype.card G ≤ E) := by
  classical
  have hu₀ : 0 < u := (show 0 < (2 * b)⁻¹ by positivity).trans_le hu
  have hs := smooth_abs_le T hF hu₀ q
  have hs' : |∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0| ≤ Fintype.card G :=
    hs.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _))
  have hp' := poly_abs_le T K.sym hp hb hu₀.le hu₁ hu₄ q
  have hk := mul_le_mul_of_nonneg_left (kinetic_ge_test T q K.geom i u)
    (show 0 ≤ b by positivity)
  rw [exponent_parts]
  refine ⟨?_, fun hq => ?_⟩
  · linarith [neg_abs_le (T.polySum K.sym (K.poly i) b u q),
      neg_abs_le (∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0)]
  · have h := kinetic_on_cap T hv hc q i hb hu hq
    unfold roughBudget
    linarith [le_abs_self (T.polySum K.sym (K.poly i) b u q),
      le_abs_self (∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0)]

private theorem moment_with_uniform_budget {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (S : StepGeometry) (b u : ℝ) (v : Sph n) {D A : ℝ}
    (hA : 0 ≤ A) (hl : 1 ≤ Real.log b)
    (hm : Real.exp (-D * Fintype.card G * Real.log b) ≤
      (productUnif G n).real (productCap v b))
    [IsProbabilityMeasure (productUnif G n)]
    {d : Config G n → ℝ} (hd : Continuous d) (hpos : ∀ q, 0 < d q)
    [IsProbabilityMeasure ((productUnif G n).withDensity fun q => ENNReal.ofReal (d q))]
    {t : ℝ} (ht : 0 ≤ t)
    (hlo : ∀ q ∈ productCap v b, t * Real.exp (-A * Fintype.card G) ≤ d q)
    (hhi : ∀ q, Real.exp (b * ∑ e : EdgeOf G, surrogate S.c₀ S.dStar u ‖T.diff q e‖) *
      d q ≤ t * Real.exp (A * Fintype.card G)) :
    (∫ q, Real.exp (b * ∑ e : EdgeOf G, surrogate S.c₀ S.dStar u ‖T.diff q e‖)
      ∂(productUnif G n).withDensity (fun q => ENNReal.ofReal (d q))) ≤
      Real.exp ((2 * A + D) * Fintype.card G * Real.log b) := by
  have hdi : Integrable d (productUnif G n) :=
    hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (moment_le_of_cap hd.measurable hdi (fun q => (hpos q).le)
    (measurableSet_productCap v b) (m := D * Fintype.card G * Real.log b)
    (by simpa only [neg_mul] using hm) (fun _ => (Real.exp_pos _).le)
    (by simpa only [neg_mul] using hlo) hhi ht).trans ?_
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2 * A * (Fintype.card G : ℝ) by positivity)
  linarith

private theorem bare_density (n : ℕ) (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ q : Config (X.Grp 0) n,
      X.locDensity g b β 0 q = Z⁻¹ * Real.exp (-periodEnergy (X.per 0).proj β q) := by
  let v : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp⟩
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := (LocBareDensity.proof n hn X g b β (fun _ => v)).1
  exact ⟨Z, hZ, fun q => by
    change X.locDensity g b β 0 q = Z⁻¹ * X.gibbs β q
    rw [TorusChain.locDensity, TorusChain.observed, div_eq_inv_mul]⟩

private theorem regular_density {n i : ℕ} (hn : 3 ≤ n) (hi : 0 < i) (K : StepRules)
    (s : StepScales n) (A : ℕ → ℝ) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (X : TorusChain) (hX : X.IsCompatible K.grid i)
    (hr : ∀ k < i, (K.grid k).IsRegular A ∧ 0 < b k)
    (ha : K.IsAvailable s β b Y i X)
    (hpos : ∀ q : Config (X.Grp i) n, 0 < X.locDensity K.grid b β i q) :
    ∃ F : TermFamily ℝ n (X.Grp i), ∃ V : WeightFamily ℝ n (X.Grp i),
      F.IsRegular (X.per i) 8 (s.M i) (s.u i) 64 (s.δ i) ∧
      V.IsRegular (X.per i) (s.M i) (s.u i) 64 (s.ω i) ∧
      ∃ t : ℝ, 0 ≤ t ∧ ∀ q : Config (X.Grp i) n,
        X.locDensity K.grid b β i q =
          t * Real.exp (locExponent (X.per i) K i (b i) (s.u i) F false 0 q q) *
            (X.per i).coverSum V (s.u i) q := by
  let Z := periodPartition (X.per 0).proj n β
  let vol := (Y i).vol * (Fintype.card (X.Grp i) : ℝ)
  let v : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp⟩
  have hZ : 0 < Z := (LocBareDensity.proof n hn X K.grid b β (fun _ => v)).1
  obtain ⟨F, V, hF, hV, _, hEq⟩ := LocDensityIdentity.proof n hn K s A β b Y i X hX hr ha
    i le_rfl hi 0 (fun z _ _ => by unfold euclNorm; positivity)
  refine ⟨F, V, hF, hV, Real.exp vol / Z, by positivity, fun q => ?_⟩
  have h := (hEq q).2
  change Real.exp (vol + _) * _ = Z * Real.exp (-X.locAction K.grid b β i q) at h
  rw [Real.exp_add, TorusChain.locAction, neg_neg, Real.exp_log (hpos q)] at h
  rw [show Real.exp vol / Z * Real.exp (locExponent (X.per i) K i (b i) (s.u i)
      F false 0 q q) * (X.per i).coverSum V (s.u i) q =
    (Real.exp vol * Real.exp (locExponent (X.per i) K i (b i) (s.u i)
      F false 0 q q) * (X.per i).coverSum V (s.u i) q) / Z by ring]
  exact (eq_div_iff hZ.ne').mpr (by rw [mul_comm]; exact h.symm)


theorem LocRoughMoment.proof : LocRoughMoment.Stmt := by
  intro n L _ hn hL φ A K C σ hv hc hpoly P D hP
  obtain ⟨b₀, hb₀, hsc⟩ := rough_scales P D (by linarith)
  obtain ⟨Dcap, hDcap, hcap⟩ := productCap_mass n (by omega)
  let B := roughBudget C
  have hC : 0 ≤ C := by simpa using hv.bound 0 0 ∅
  have hB : 0 ≤ B := by dsimp [B, roughBudget]; positivity
  have hB1 : 1 ≤ B := by dsimp [B, roughBudget]; nlinarith [sq_nonneg C]
  refine ⟨2 * B + Dcap, b₀, by linarith, hb₀, ?_⟩
  intro s β b Y i X hX hr hβ hs hb ha
  dsimp only
  obtain ⟨hlog, hb1, hu, hu₁, hu₄, hδ, hω⟩ := hsc s i (b i) hs hb
  let v : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp⟩
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure (productUnif (X.Grp i) n) := by unfold productUnif; infer_instance
  obtain ⟨hcont, hpos, hμ, _⟩ := (LocHistoryMarginals.proof n hn K.grid A b β i X hX hr).2
    (Fin.last i)
  change Continuous (X.locDensity K.grid b β i) at hcont
  change ∀ q, 0 < X.locDensity K.grid b β i q at hpos
  change IsProbabilityMeasure (X.locMarginal (n := n) K.grid b β i) at hμ
  let : IsProbabilityMeasure ((productUnif (X.Grp i) n).withDensity
      fun q => ENNReal.ofReal (X.locDensity K.grid b β i q)) := hμ
  change (∫ q, _ ∂(productUnif (X.Grp i) n).withDensity
    (fun q => ENNReal.ofReal (X.locDensity K.grid b β i q))) ≤ _
  by_cases hi : i = 0
  · subst i
    obtain ⟨Z, hZ, hd⟩ := bare_density n hn X K.grid b β
    refine moment_with_uniform_budget (X.per 0) K.geom (b 0) (s.u 0) v hB hlog
      (hcap v (b 0) hlog hb1) hcont hpos (t := Z⁻¹) (by positivity) ?_ ?_
    · intro q hq
      rw [hd]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have he := bare_energy_on_cap (X.per 0) q hb1
        (fun e => productCap_chord hq ((X.per 0).tip e) e.1)
      rw [hβ] at he
      linarith [mul_le_mul_of_nonneg_right hB1 (Nat.cast_nonneg (Fintype.card (X.Grp 0)))]
    · intro q
      rw [hd, mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have he := bare_test_le_energy (X.per 0) hv hc (show 0 ≤ b 0 by positivity)
        (u := s.u 0) q
      rw [hβ] at he ⊢
      linarith [mul_nonneg hB (Nat.cast_nonneg (Fintype.card (X.Grp 0)))]
  · have ha' := ha.resolve_left hi
    obtain ⟨F, V, hF, hV, t, ht, hd⟩ :=
      regular_density hn (Nat.pos_of_ne_zero hi) K s A β b Y X hX hr ha' hpos
    refine moment_with_uniform_budget (X.per i) K.geom (b i) (s.u i) v hB hlog
      (hcap v (b i) hlog hb1) hcont hpos ht ?_ ?_
    · intro q hq
      have hh (e : EdgeOf (X.Grp i)) : ‖(X.per i).diff q e‖ ≤ (2 * b i)⁻¹ :=
        productCap_chord hq ((X.per i).tip e) e.1
      rw [hd, DriftFiniteSide.coverSum_eq_one_of_short (X.per i) V (s.u i) q
        (fun e => (hh e).trans hu), mul_one]
      apply mul_le_mul_of_nonneg_left _ ht
      exact Real.exp_le_exp.mpr
        ((observed_exponent_bounds (X.per i) K i hv hc (hpoly i) hb1 hu hu₁ hu₄ hF hδ q).2 hh)
    · intro q
      let T := X.per i
      let E := locExponent T K i (b i) (s.u i) F false 0 q q
      let M := b i * ∑ e : EdgeOf (X.Grp i), surrogate K.geom.c₀ K.geom.dStar (s.u i) ‖T.diff q e‖
      have hE : E + M ≤ (640 * C + 1) * Fintype.card (X.Grp i) :=
        (observed_exponent_bounds T K i hv hc (hpoly i) hb1 hu hu₁ hu₄ hF hδ q).1
      have hV' : T.coverSum V (s.u i) q ≤ Real.exp (Fintype.card (X.Grp i) : ℝ) := by
        refine (le_abs_self _).trans ((cover_abs_le T hV q).trans (Real.exp_le_exp.mpr ?_))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
      rw [hd]
      change Real.exp M * (t * Real.exp E * T.coverSum V (s.u i) q) ≤ _
      calc
        _ = t * Real.exp (E + M) * T.coverSum V (s.u i) q := by rw [Real.exp_add]; ring
        _ ≤ t * Real.exp (E + M) * Real.exp (Fintype.card (X.Grp i) : ℝ) :=
          mul_le_mul_of_nonneg_left hV' (by positivity)
        _ = t * Real.exp (E + M + Fintype.card (X.Grp i)) := by
          rw [Real.exp_add (E + M), mul_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ ht
          apply Real.exp_le_exp.mpr
          dsimp [B, roughBudget]
          nlinarith [mul_nonneg (sq_nonneg C) (Nat.cast_nonneg (Fintype.card (X.Grp i)))]

end SigmaModel

