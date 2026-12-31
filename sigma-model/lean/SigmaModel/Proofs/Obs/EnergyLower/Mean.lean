module

public import SigmaModel.Proofs.Obs.EnergyLower.Geometry

/-! Regional mean discrepancies of EnergyLower (L1284–L1292, L6861–L6865). -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ObsEnergyLower

open Classical EnergyLowerAt ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {n : ℕ} {X : Data G G' n} {A : ℕ → ℝ}

noncomputable def meanLong (X : Data G G' n) (Y : G') : ℝ :=
  ∑ e ∈ internalEdges X.g, longChord (fun k => X.q (X.T.siteOf X.g X.T' Y k)) X.u e

noncomputable def meanError (X : Data G G' n) (Y : G') : Amb n :=
  EnergyLowerAt.blockMean X.T X.T' X.g X.q Y - X.mh Y

omit [Fintype G] [Fintype G'] in
theorem meanLong_nonneg (Y : G') : 0 ≤ meanLong X Y := by
  unfold meanLong longChord
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

omit [Fintype G] [Fintype G'] in
theorem mean_bound (h : Valid X A) (Y : G') :
    ‖EnergyLowerAt.blockMean X.T X.T' X.g X.q Y‖ ≤ 1 := by
  unfold EnergyLowerAt.blockMean StepGrid.mean
  refine (norm_sum_le _ _).trans ?_
  have hn (k : Lattice) : ‖(X.q (X.T.siteOf X.g X.T' Y k) : Amb n)‖ = 1 := by simp
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (grid_weight_nonneg h.grid _),
    hn, mul_one]
  rw [Finset.sum_subtype X.g.block (fun _ => Iff.rfl)]
  exact (grid_weight_sum h.grid).le

omit [Fintype G] [Fintype G'] in
theorem direction_norm (h : Valid X A) (Y : G') : ‖X.mh Y‖ = 1 := by
  rcases h.direction Y with ⟨hm, he⟩ | ⟨_, k, _, _, he⟩
  · rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (by linarith : ‖X.g.mean fun k =>
        (X.q (X.T.siteOf X.g X.T' Y k) : Amb n)‖ ≠ 0)]
  · rw [he]
    simp

omit [Fintype G] [Fintype G'] in
theorem local_mean_bound (h : Valid X A) {C : ℝ}
    (hm : ∀ (n : ℕ) (g : StepGrid) (s : Lattice → Sph n) (mhat : Amb n) (u : ℝ),
      g.IsRegular A → 0 ≤ u → g.IsDirection (fun k => (s k : Amb n)) mhat →
      ‖g.mean (fun k => (s k : Amb n)) - mhat‖ ≤
        256 * (g.side : ℝ) ^ 2 * u ^ 2 +
          C / g.side * ∑ e ∈ internalEdges g, longChord s u e)
    (Y : G') :
    ‖meanError X Y‖ ≤ 256 * (X.g.side : ℝ) ^ 2 * X.u ^ 2 +
      C / X.g.side * meanLong X Y :=
  hm n X.g (fun k => X.q (X.T.siteOf X.g X.T' Y k)) (X.mh Y) X.u
    h.grid h.upos.le (h.direction Y)

def internalFine (X : Data G G' n) (Y : G') (e : EdgeOf Lattice) : EdgeOf G :=
  (X.T.siteOf X.g X.T' Y e.1, e.2)

omit [Fintype G] [Fintype G'] in
private theorem internal_chord (Y : G') (e : EdgeOf Lattice) :
    (X.q (X.T.siteOf X.g X.T' Y (e.1 + unitStep e.2)) : Amb n) -
      X.q (X.T.siteOf X.g X.T' Y e.1) = X.T.diff X.q (internalFine X Y e) := by
  unfold Periods.diff Periods.tip Periods.step internalFine Periods.siteOf
  rw [← map_add]
  congr 2
  abel

omit [Fintype G] [Fintype G'] in
private theorem internal_mem {e : EdgeOf Lattice} (he : e ∈ internalEdges X.g) :
    e.1 ∈ X.g.block :=
  (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1

omit [Fintype G] in
private theorem internal_injOn (h : Valid X A) :
    Set.InjOn (fun p : G' × EdgeOf Lattice => internalFine X p.1 p.2)
      (↑(X.means ×ˢ internalEdges X.g) : Set (G' × EdgeOf Lattice)) := by
  intro p hp q hq he
  have hp' := internal_mem (X := X) (Finset.mem_product.mp hp).2
  have hq' := internal_mem (X := X) (Finset.mem_product.mp hq).2
  let E := blockSiteEquiv h.grid.lawful h.coarse
  have hE : E (p.1, ⟨p.2.1, hp'⟩) = E (q.1, ⟨q.2.1, hq'⟩) := by
    simp only [E, blockSiteEquiv_apply]
    exact congrArg (fun e : EdgeOf G => e.1) he
  have h' := E.injective hE
  apply Prod.ext
  · exact congrArg (fun p : G' × X.g.block => p.1) h'
  · exact Prod.ext (congrArg (fun p : G' × X.g.block => p.2.val) h')
      (congrArg (fun e : EdgeOf G => e.2) he)

theorem sum_meanLong (h : Valid X A) :
    ∑ Y ∈ X.means, meanLong X Y ≤ ∑ e ∈ X.longs, ‖X.T.diff X.q e‖ := by
  let P : Finset (G' × EdgeOf Lattice) := X.means ×ˢ internalEdges X.g
  let inj (p : G' × EdgeOf Lattice) := internalFine X p.1 p.2
  let P' := P.filter fun p => X.u < ‖X.T.diff X.q (inj p)‖
  have hsub : P'.image inj ⊆ X.longs := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hp', hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hY, he'⟩ := Finset.mem_product.mp hp'
    have hn : X.Near (7 * X.M) (X.base p.1) := (Finset.mem_filter.mp hY).2
    apply long_of_near h _ _ hl
    apply near_transfer hn (offset_dist h p.1 (internal_mem he'))
    linarith [h.range, M_pos h]
  have hinj : Set.InjOn inj (↑P' : Set (G' × EdgeOf Lattice)) :=
    (internal_injOn h).mono (Finset.filter_subset _ _)
  calc
    _ = ∑ p ∈ P, (if X.u < ‖X.T.diff X.q (inj p)‖ then ‖X.T.diff X.q (inj p)‖ else 0) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro Y _
      unfold meanLong
      apply Finset.sum_congr rfl
      intro e _
      simp only [longChord, internal_chord, inj]
    _ = ∑ p ∈ P', ‖X.T.diff X.q (inj p)‖ := by rw [Finset.sum_filter]
    _ = ∑ e ∈ P'.image inj, ‖X.T.diff X.q e‖ := by rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _

end SigmaModel.ObsEnergyLower
