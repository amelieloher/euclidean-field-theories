module

public import SigmaModel.Statements.Cal.Smoothing
public import SigmaModel.Proofs.Compact.Force.Geometry
public import SigmaModel.Proofs.Moves.TerminalSelectors.Compare

/-!
# Retraction of fields and tangent velocities for CalCancelContraction
P2:L4889–4891 and P2:L4944.
-/

public section

open scoped Topology

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Filter Bg.PathGeometry

private theorem retraction_distance {R : ℕ} (f : Site R R → Site R R)
    (hf : ∀ z z', siteDist z z' = 1 → siteDist (f z) (f z') ≤ 1)
    (x y : Site R R) : siteDist (f x) (f y) ≤ siteDist x y := by
  let F := fun z => (siteDist (f x) (f z) : ℝ)
  have he (z : Site R R) (j : Fin 2) : ‖F (z + step R R j) - F z‖ ≤ 1 := by
    have hstep := dist_step_le (z, j)
    change siteDist z (z + step R R j) ≤ 1 at hstep
    have h : siteDist (f z) (f (z + step R R j)) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (siteDist z (z + step R R j)) with h | h
      · rw [← (dist_zero_iff _ _).1 h]
        simp [siteDist]
      · exact hf _ _ (by omega)
    rw [Real.norm_eq_abs, abs_le]
    have h₁ := dist_triangle (f x) (f z) (f (z + step R R j))
    have h₂ := dist_triangle (f x) (f (z + step R R j)) (f z)
    rw [dist_comm (f (z + step R R j)) (f z)] at h₂
    have h₁' : siteDist (f x) (f (z + step R R j)) ≤ siteDist (f x) (f z) + 1 := by omega
    have h₂' : siteDist (f x) (f z) ≤ siteDist (f x) (f (z + step R R j)) + 1 := by omega
    have ha : (siteDist (f x) (f (z + step R R j)) : ℝ) ≤ siteDist (f x) (f z) + 1 := by
      exact_mod_cast h₁'
    have hb : (siteDist (f x) (f z) : ℝ) ≤ siteDist (f x) (f (z + step R R j)) + 1 := by
      exact_mod_cast h₂'
    dsimp [F]
    constructor <;> linarith
  have h := CompactForce.path_lipschitz F he x y
  simp only [F, (dist_zero_iff _ _).2 rfl, Nat.cast_zero, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul] at h
  exact_mod_cast h

private theorem retraction_chords {R n m : ℕ} [NeZero R]
    {x : Site R R} {V : Config (Site R R) n} {u : ℝ} (hR : 3 ≤ R) (hu : 0 ≤ u)
    (f : Site R R → Site R R) (hmem : ∀ z, f z ∈ ball x m)
    (hf : ∀ z z', siteDist z z' = 1 → siteDist (f z) (f z') ≤ 1)
    (hV : ∀ e : Bond R, e.1 ∈ ball x m → e.tip ∈ ball x m → chord V e ≤ u) :
    ∀ e : Bond R, chord (V ∘ f) e ≤ u := by
  intro e
  have hd : siteDist (f e.1) (f e.tip) ≤ 1 :=
    (retraction_distance f hf e.1 e.tip).trans (dist_step_le e)
  rcases Nat.eq_zero_or_pos (siteDist (f e.1) (f e.tip)) with h | h
  · simpa [chord, (dist_zero_iff _ _).1 h] using hu
  · obtain ⟨a, ha | ha⟩ := CompactTerminalSelectors.exists_bond_of_adjacent hR (by omega :
        siteDist (f e.1) (f e.tip) = 1)
    · have hb := hV a (ha.1 ▸ hmem e.1) (ha.2 ▸ hmem e.tip)
      simpa [chord, ha.1, ha.2] using hb
    · have hb := hV a (ha.1 ▸ hmem e.tip) (ha.2 ▸ hmem e.1)
      simpa [chord, ha.1, ha.2, norm_sub_rev] using hb

private theorem patch_centre {R : ℕ} (x : Site R R) (m : ℕ) : x ∈ ball x m := by
  refine Finset.mem_image.mpr ⟨(m, m), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · ext <;> simp

/-- The retraction makes the chord bound global and preserves the allowed linear growth of
tangent velocities. -/
theorem SmoothTests_retraction_bounds {s : Schedule} {hs : s.Valid} {l m : ℕ}
    {S : SmoothTests s l} {i₀ i₁ i : Fin (s.J+1)} (hS : S.Geometry i₀ i₁ m)
    (hi₀ : i₀ ≤ i) (hi₁ : i ≤ i₁)
    (x : s.LevelSite true i) (V : Level s true i) {ε : ℝ} (hε : 0 ≤ ε)
    (hV : cancelGood i x m ε V) :
    let f := S.retraction i x
    (∀ e : Bond (s.sideAt true i), chord (V ∘ f) e ≤ 3*ε) ∧
    ∀ w : s.LevelSite true i → Amb s.n,
      (∀ z, inner ℝ (V z : Amb s.n) (w z) = 0 ∧ ‖w z‖ ≤ 1 + siteDist z x) →
      ∀ z, inner ℝ ((V ∘ f) z : Amb s.n) ((w ∘ f) z) = 0 ∧
        ‖(w ∘ f) z‖ ≤ 1 + siteDist z x := by
  have := s.levelNeZero hs true i
  intro f
  have hgeo := hS i hi₀ hi₁ x
  have hR : 3 ≤ s.sideAt true i := hs.2.2.2.2.2.2.2.2.1 true i (by omega)
  have hadj z z' := (hgeo z).2.2 z'
  refine ⟨retraction_chords hR (by positivity : 0 ≤ 3*ε) f
    (fun z => (hgeo z).1) hadj hV, fun w hw z => ⟨(hw (f z)).1, ?_⟩⟩
  have h := retraction_distance f hadj z x
  have hfix : f x = x := (hgeo x).2.1 (patch_centre x m)
  rw [hfix] at h
  have h' : (siteDist (f z) x : ℝ) ≤ siteDist z x := by exact_mod_cast h
  exact (hw (f z)).2.trans (add_le_add_right h' 1)

/-- On nonzero spins the normalization of a readout commutes with a reindexing. -/
theorem hasFDerivAt_normalizedExtension_reindex {X Y E : Type*} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (f : X → Y) (V : Config Y n) (F : Config X n → E)
    (L : (X → Amb n) →L[ℝ] E)
    (hF : HasFDerivAt (normalizedExtension F) L (Bg.ambientConfig (V ∘ f))) :
    HasFDerivAt (normalizedExtension (fun V' : Config Y n => F (V' ∘ f)))
      (L.comp (ContinuousLinearMap.pi fun x : X =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb n) (f x)))
      (Bg.ambientConfig V) := by
  classical
  let P := ContinuousLinearMap.pi fun x : X =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb n) (f x)
  have hh : HasFDerivAt (normalizedExtension F ∘ P) (L.comp P) (Bg.ambientConfig V) :=
    hF.comp (Bg.ambientConfig V) P.hasFDerivAt
  have hV : ∀ y, (V y : Amb n) ≠ 0 := fun y => norm_ne_zero_iff.mp (by simp)
  have hnear : ∀ᶠ v : Y → Amb n in 𝓝 (Bg.ambientConfig V), ∀ y, v y ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun y => (continuous_apply y).continuousAt.eventually_ne (hV y)
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with v hv
  have hP : ∀ x, P v x ≠ 0 := fun x => hv (f x)
  rw [Function.comp_apply]
  unfold normalizedExtension
  rw [dite_eq_left hP, dite_eq_left hv]
  rfl

/-- Reindexing the spins preserves local differentiability through normalization. -/
theorem contDiffAt_normalizedExtension_reindex {X Y E : Type*} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (f : X → Y) (V : Config Y n) (F : Config X n → E)
    (hF : ContDiffAt ℝ 1 (normalizedExtension F) (Bg.ambientConfig (V ∘ f))) :
    ContDiffAt ℝ 1 (normalizedExtension (fun V' : Config Y n => F (V' ∘ f)))
      (Bg.ambientConfig V) := by
  let P := ContinuousLinearMap.pi fun x : X =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb n) (f x)
  have hc : ContDiffAt ℝ 1 (normalizedExtension F ∘ P) (Bg.ambientConfig V) :=
    hF.comp (Bg.ambientConfig V) P.contDiff.contDiffAt
  have hV : ∀ y, (V y : Amb n) ≠ 0 := fun y => norm_ne_zero_iff.mp (by simp)
  have hnear : ∀ᶠ v : Y → Amb n in 𝓝 (Bg.ambientConfig V), ∀ y, v y ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun y => (continuous_apply y).continuousAt.eventually_ne (hV y)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with v hv
  have hP : ∀ x, P v x ≠ 0 := fun x => hv (f x)
  rw [Function.comp_apply]
  unfold normalizedExtension
  rw [dite_eq_left hP, dite_eq_left hv]
  rfl

end SigmaModel.CalCancelContraction
