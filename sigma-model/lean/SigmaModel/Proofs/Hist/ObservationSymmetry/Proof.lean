module

public import SigmaModel.Statements.Hist.DataSymmetry
public import SigmaModel.Proofs.Hist.ObservationSymmetry.Pass

/-!
# `HistoryObservationSymmetry.Stmt` (P2:L1864, L2993)

The step data of an observation on a regular reference grid have the symmetries of that
grid, block translations across the periodic cut included: a `Hist.StepSymmetry` over every
generator of `Grid.Symmetry`. The test labels are permuted by the action on the fine and
coarse bonds and sites, and the marks by the equivalences of the symmetric rules.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

namespace HistoryObservationSymmetry

open CompactPenaltyRegularity

/-- A small cutoff energy puts a configuration on the chart. -/
private theorem mem_chart_of_ecut {n R : ℕ} [NeZero R] {rate s τ : ℝ}
    {V : Config (Site R R) n} (h : Ecut rate V < s) (hs : s < τ ^ Compact.p) (hτ : 0 ≤ τ) :
    V ∈ chart τ := by
  intro e
  have hp : (0 : ℝ) < Compact.p := by norm_num [Compact.p]
  have h0 : bondDistance e.1 e = 0 := by
    have : siteDist e.1 e.1 = 0 := by simp [siteDist]
    simp [bondDistance, this]
  have h1 : chord V e ^ Compact.p ≤ weightedEnergy rate V e.1 := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun e' => Real.exp (-rate * bondDistance e.1 e') * chord V e' ^ Compact.p)
      (fun e' _ => ?_) (Finset.mem_univ e))
    · simp [h0]
    · exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h2 : weightedEnergy rate V e.1 ≤ Ecut rate V :=
    le_ciSup (f := fun x => weightedEnergy rate V x) (Set.finite_range _).bddAbove e.1
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hτ hp).mp ((h1.trans h2).trans_lt (h.trans hs))

variable {n : ℕ} {g : Grid} {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} {φ : ℝ → ℝ}
  {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n} {t : Tests}

/-- The incoming energy of P2:L1463 is invariant on the chart. -/
private theorem incoming_perm (I : GridIsometry g φ t.τ U S σ f) (B : Bonds g σ f)
    {q : Config g.X n} (hq : q ∈ chart t.τ) (V : Config g.Y n) :
    g.Aincoming φ t U (q ∘ f.symm, V ∘ σ.symm) = g.Aincoming φ t U (q, V) := by
  have hU : U (q ∘ f.symm) = U q := by
    have h := I.energy _ ((chart_perm B.fine_joins t.τ q).mpr hq)
    have e : (q ∘ f.symm) ∘ f = q := by
      funext x
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [e] at h
    exact h.symm
  have hV : t.V (q ∘ f.symm) = t.V q := by
    unfold Tests.V
    rw [← Equiv.sum_comp B.fine]
    simp only [chord_perm (B.fine_joins _)]
  have hW : g.Wzero φ (q ∘ f.symm) (V ∘ σ.symm) = g.Wzero φ q V := by
    unfold Grid.Wzero
    rw [← Equiv.sum_comp σ]
    simp only [noiseChord_perm I]
  have hN : g.Nzero φ t (q ∘ f.symm) (V ∘ σ.symm) = g.Nzero φ t q V := by
    unfold Grid.Nzero
    rw [← Equiv.sum_comp σ]
    simp only [noiseChord_perm I]
  simp only [Grid.Aincoming, hU, hV, hW, hN]

/-- The output domain of the observation step is invariant. -/
private theorem output_perm (I : GridIsometry g φ t.τ U S σ f) (B : Bonds g σ f)
    (ht : t.Valid) (hT : 8 * t.T < t.τ ^ Compact.p) (r : State g.X g.Y n) :
    (Ecut t.rate r.2 < 8 * t.T ∧ ∀ x, residualChord r.1 (S r.2) x ≤ 2 * t.σ) ↔
      (Ecut t.rate (r.2 ∘ σ.symm) < 8 * t.T ∧
        ∀ x, residualChord (r.1 ∘ f.symm) (S (r.2 ∘ σ.symm)) x ≤ 2 * t.σ) := by
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  rw [ecut_perm I.coarse_dist B.coarse_joins]
  refine and_congr_right fun h => ?_
  have hV : r.2 ∈ chart t.τ := mem_chart_of_ecut h hT hτ.le
  have hV4 : r.2 ∘ σ.symm ∈ chart (4 * t.τ) := fun e =>
    ((chart_perm B.coarse_joins t.τ _).mpr hV e).trans (by linarith)
  have hc (x : g.X) : S (r.2 ∘ σ.symm) (f x) = S r.2 x := by
    have e : (r.2 ∘ σ.symm) ∘ σ = r.2 := by
      funext Y
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [← I.centre _ hV4 x, e]
  rw [← f.forall_congr_right (q := fun x =>
    residualChord (r.1 ∘ f.symm) (S (r.2 ∘ σ.symm)) x ≤ 2 * t.σ)]
  simp only [residualChord, Function.comp_apply, Equiv.symm_apply_apply, hc]

/-- The stencils of the incoming bond cutoffs are carried. -/
private theorem cutoffStencil_perm (I : GridIsometry g φ t.τ U S σ f) (x : g.X) (r : ℕ) :
    (ball (f x) r).image g.index = ((ball x r).image g.index).map σ.toEmbedding := by
  have hball : ball (f x) r = (ball x r).map f.toEmbedding := by
    ext z
    obtain ⟨z, rfl⟩ := f.surjective z
    rw [mem_ball_perm I.fine_max, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rw [hball, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image,
    Finset.image_image]
  exact Finset.image_congr fun z _ => I.index z

/-- The literal coefficients `J` vanish away from the ends of the label. -/
private theorem literal_support (C : ℝ) (a : g.InputChord → Bond g.coarse → ℝ) (C₂ : ℝ)
    (j : g.InputChord) (x : g.X)
    (h : (Allocation.literal g t C a (g.bCoeff φ C₂)).J j x ≠ 0) :
    g.index x ∈ g.testEnds (Sum.inl j) := by
  have hb : g.bCoeff φ C₂ j x ≠ 0 := right_ne_zero_of_mul h
  rcases j with e | Y
  · change g.index x ∈ ({g.index e.1, g.index e.tip} : Finset g.Y)
    have hx : x = e.1 ∨ x = e.tip := by
      by_contra hx
      exact hb (ite_eq_right hx)
    rcases hx with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · change g.index x ∈ ({Y} : Finset g.Y)
    rw [Finset.mem_singleton]
    by_contra hx
    have hraw : g.raw φ Y x = 0 := ite_eq_right hx
    exact right_ne_zero_of_mul (a := C₂) hb (by simp only [Grid.Q, hraw, zero_div])

end HistoryObservationSymmetry

open HistoryObservationSymmetry in
/-- P2:L1864, L2993: the step data of an observation on a regular reference grid have every
symmetry of the grid, wrapped translations included. -/
theorem HistoryObservationSymmetry.proof : HistoryObservationSymmetry.Stmt := by
  intro n _ φ hφ t ht cτ cm L j₀ M _ C C₁ c₁ C₂ c₂ _ _ _ _ _
  refine ⟨4 * j₀ + 2, by omega, ?_⟩
  intro k D b θ B _ _ _ _ a hlit hguard hsize hreg hS hU rules hfam hsym E budget cap σ f hgs
  obtain ⟨hleg, _, hj, _, hA, hLC⟩ := hlit
  have I := gridIsometry hleg hreg hφ (τ := t.τ) hS hU hgs
  obtain ⟨Bd⟩ := exists_bonds hleg I.fine_dist I.coarse_dist
  have hinv : InvariantAllocation a.A Bd := by
    rw [hA]
    exact invariant_literal I Bd t C C₁ c₁ C₂ c₂ M
  have hJ : ∀ j x, a.A.J j x ≠ 0 → a.g.index x ∈ a.g.testEnds (Sum.inl j) := by
    rw [hA]
    exact literal_support _ _ _
  have hrad : a.j₀ ≤ passRadius a.M a.j₀ t.rcut := by
    unfold passRadius
    omega
  -- the symmetric rules over the permutation of the labels
  have hrules := fun j => hsym σ f hgs j (Bd.label j)
    (show (a.g.movePassData φ t cτ cm b θ a.A a.S a.j₀ a.M).patch (Bd.label j) =
        ((a.g.movePassData φ t cτ cm b θ a.A a.S a.j₀ a.M).patch j).map σ.toEmbedding by
      change a.g.testPatch a.A a.j₀ t.rcut (Bd.label j) ∪
          a.g.guardPatch (passRadius a.M a.j₀ t.rcut) (Bd.label j) =
        (a.g.testPatch a.A a.j₀ t.rcut j ∪
          a.g.guardPatch (passRadius a.M a.j₀ t.rcut) j).map σ.toEmbedding
      rw [testPatch_perm I Bd hinv, guardPatch_perm I Bd, Finset.map_union])
    (fun r => extendedPass_perm I Bd hleg (hj ▸ hLC) hrad (hj ▸ hsize) ht rfl hinv hJ
      cτ cm b θ j r.1 r.2)
  choose hpatch hmoving e hmeas _ hequi using hrules
  have hborel : ∀ j, BorelSpace (rules j).Mark := fun j => (hfam.2.1 j).1.2.1
  refine ⟨
    { block := σ
      fine := f
      observation := σ
      label := Bd.label
      mark := fun j =>
        haveI := hborel j
        haveI := hborel (Bd.label j)
        (e j).toMeasurableEquiv },
    ⟨I.index, fun _ => rfl, fun j => ⟨hpatch j, hmoving j, hmeas j⟩,
      fun r => (chart_perm Bd.fine_joins t.τ r.1).symm,
      fun r => output_perm I Bd ht hguard.2.1 r, fun r hr => ?_, fun r x => ⟨?_, ?_⟩,
      fun r Y => ⟨?_, ?_⟩,
      fun j r => ⟨(hequi j r).1, fun mark =>
        ⟨((hequi j r).2 mark).1, ((hequi j r).2 mark).2.1⟩⟩⟩,
    rfl, rfl, rfl⟩
  · have hr' : r.1 ∘ f.symm ∈ chart t.τ := (chart_perm Bd.fine_joins t.τ r.1).mpr hr
    refine (ite_eq_left hr').trans (Eq.trans ?_ (ite_eq_left hr).symm)
    exact incoming_perm I Bd hr r.2
  · exact cutoff_perm I.fine_dist Bd.fine_joins t r.1 x
  · exact cutoffStencil_perm I x (t.rcut + 1)
  · change extendPass (cm.f (1 - ‖a.g.mean φ (r.1 ∘ f.symm) (σ Y)‖))
        (t.noiseCut.f (a.g.noiseChord φ (r.1 ∘ f.symm) (r.2 ∘ σ.symm) (σ Y))) =
      extendPass (cm.f (1 - ‖a.g.mean φ r.1 Y‖))
        (t.noiseCut.f (a.g.noiseChord φ r.1 r.2 Y))
    rw [mean_perm I, noiseChord_perm I]
  · exact (Finset.map_singleton σ.toEmbedding Y).symm

end SigmaModel
