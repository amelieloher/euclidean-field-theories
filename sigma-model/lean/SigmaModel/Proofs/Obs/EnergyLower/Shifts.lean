module

public import SigmaModel.Proofs.Obs.EnergyLower.Fields

/-! Bounds of the shifted fields and the fine losses (L1264, L1277–L1281). -/

public section

namespace SigmaModel.ObsEnergyLower

open Classical EnergyLowerAt ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {n : ℕ} {X : Data G G' n} {A : ℕ → ℝ} {c B D τ K : ℝ}

omit [Fintype G] [Fintype G'] in
theorem mixed_range (h : Valid X A) (hb : Bounds X c B D τ)
    (ρ : RowOf G) (r : RowOf G') (hne : X.cut.isoM (Sum.inl ρ) r ≠ 0) :
    X.T.dist (rowSite ρ) (X.base (rowSite r)) ≤ (cutRange X.M : ℝ) + X.g.side := by
  have hd := (le_max_right 0 _).trans (hb.M₁.range ρ r hne)
  change X.T.dist (rowSite ρ) (X.base (rowSite r)) / X.g.side - 1 ≤
    (cutRange X.M : ℝ) / X.g.side at hd
  have hh := sub_le_iff_le_add.mp hd
  rw [← div_self (side_pos h).ne', ← add_div] at hh
  exact (div_le_div_iff_of_pos_right (side_pos h)).mp hh

omit [Fintype G] [Fintype G'] in
theorem coarse_range (h : Valid X A) (hb : Bounds X c B D τ)
    (Y : G') (r : RowOf G') (hne : X.cut.isoM (Sum.inr Y) r ≠ 0) :
    X.T.dist (X.base Y) (X.base (rowSite r)) ≤ X.M := by
  refine (base_dist_le h Y (rowSite r)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hb.M₂.range Y r hne) (side_pos h).le).trans ?_
  rw [mul_div_cancel₀ _ (side_pos h).ne']
  exact cut_le X.M

theorem fine_shift (h : Valid X A) (hb : Bounds X c B D τ) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hz : ∀ r : RowOf G', X.Near (6 * X.M) (X.base (rowSite r)) →
      ‖X.energy.ζ r‖ ≤ K * X.u)
    (e : EdgeOf G) (he : e ∈ X.fine) (i : Fin 2) :
    ‖X.energy.zw (Sum.inl (i, e))‖ ≤ B / X.g.side * (K * X.u) := by
  have hn : X.Near (5 * X.M / 2) e.1 := (Finset.mem_filter.mp he).2
  have hrow := rowAbs_of_weighted hb.M₁.kept hc (fun _ _ => le_max_left _ _)
  change ‖∑ r, X.cut.isoM (Sum.inl (i, e)) r • X.energy.ζ r‖ ≤ _
  have hu := h.upos
  apply supported_action_bound hrow (by positivity) (i, e)
  intro r hr
  apply hz r
  apply near_transfer hn (b := (cutRange X.M : ℝ) + X.g.side)
  · rw [dist_symm]
    exact mixed_range h hb (i, e) r hr
  · linarith [cut_le X.M, h.range, M_pos h]

omit [Fintype G] in
theorem block_shift (h : Valid X A) (hb : Bounds X c B D τ) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hz : ∀ r : RowOf G', X.Near (6 * X.M) (X.base (rowSite r)) →
      ‖X.energy.ζ r‖ ≤ K * X.u)
    (Y : G') (hY : Y ∈ X.blocks) : ‖X.energy.zw (Sum.inr Y)‖ ≤ B * (K * X.u) := by
  have hn : X.Near (5 * X.M / 2) (X.base Y) := (Finset.mem_filter.mp hY).2
  have hrow := rowAbs_of_weighted hb.M₂.kept hc (fun _ _ => dist_nonneg X.T' _ _)
  change ‖∑ r, X.cut.isoM (Sum.inr Y) r • X.energy.ζ r‖ ≤ _
  have hu := h.upos
  apply supported_action_bound hrow (by positivity) Y
  intro r hr
  apply hz r
  apply near_transfer hn (b := X.M)
  · rw [dist_symm]
    exact coarse_range h hb Y r hr
  · linarith [M_pos h]

omit [Fintype G'] in
theorem fine_root_bound (h : Valid X A) (hb : Bounds X c B D τ) (hc : 0 ≤ c)
    (e : EdgeOf G) (he : e ∈ X.fine) :
    ‖X.energy.X (1, e)‖ ≤ B * X.u + ∑ f ∈ X.longs, |X.cut.root e f| * ‖X.T.diff X.q f‖ := by
  have hrow := rowAbs_of_weighted hb.root.kept hc (fun _ _ => dist_nonneg X.T _ _)
  have hn : X.Near (5 * X.M / 2) e.1 := (Finset.mem_filter.mp he).2
  have hu := h.upos
  have hpt (f : EdgeOf G) : |X.cut.root e f| * ‖X.T.diff X.q f‖ ≤
      |X.cut.root e f| * X.u +
        (if f ∈ X.longs then |X.cut.root e f| * ‖X.T.diff X.q f‖ else 0) := by
    by_cases hf : f ∈ X.longs
    · simp only [hf, ite_true]
      linarith [mul_nonneg (abs_nonneg (X.cut.root e f)) hu.le]
    · by_cases hz : X.cut.root e f = 0
      · simp [hz]
      · have hshort : ‖X.T.diff X.q f‖ ≤ X.u := by
          by_contra! hh
          apply hf
          apply long_of_near h f _ hh
          apply near_transfer hn (b := X.M)
          · rw [dist_symm]
            exact (hb.root.range e f hz).trans (cut_le X.M)
          · linarith [M_pos h]
        rw [ite_eq_right hf, add_zero]
        exact mul_le_mul_of_nonneg_left hshort (abs_nonneg _)
  change ‖∑ f, X.cut.root e f • X.T.diff X.q f‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  refine (Finset.sum_le_sum fun f _ => hpt f).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
  have heq : Finset.univ.filter (· ∈ X.longs) = X.longs := by ext; simp
  rw [heq]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by simpa only [tsum_fintype, Real.norm_eq_abs] using (hrow e).2) hu.le) le_rfl

omit [Fintype G'] in
theorem mask_witness (h : Valid X A) (e : EdgeOf G) (he : e ∈ X.fine)
    (hm : X.energy.mask e = 0) :
    X.u ≤ ∑ f ∈ X.longs,
      Real.exp (-X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) / X.R) *
        ‖X.T.diff X.q f‖ := by
  obtain ⟨f, hf, hd, hu⟩ := mask_disabled_witness X.T X.q h.upos h.Rpos hm
  have hn : X.Near (5 * X.M / 2) e.1 := (Finset.mem_filter.mp he).2
  have hnear : X.Near (14 * X.M) f.1 := by
    apply near_transfer hn (b := X.M)
    · rw [dist_symm]
      exact (fine_dist_le_place X.T e f).trans (by linarith [h.radius])
    · linarith [M_pos h]
  have hmem := long_of_near h f hnear hf
  rw [mul_comm] at hu
  exact hu.trans (Finset.single_le_sum
    (f := fun f => Real.exp (-X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f) / X.R) *
      ‖X.T.diff X.q f‖) (fun _ _ => by positivity) hmem)

theorem mask_loss (h : Valid X A) (hb : Bounds X c B D τ) (hc : 0 ≤ c)
    {a Cmask : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hz : ∀ e ∈ X.fine, ‖X.energy.zw (Sum.inl (1, e))‖ ≤ a * X.u)
    (hcount : ∀ f : EdgeOf G, ∑ e ∈ X.fine,
      Real.exp (-(1 / X.R) * X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace f)) ≤ Cmask) :
    ∑ e ∈ X.fine, (if X.energy.mask e = 0 then
      ‖X.energy.zw (Sum.inl (1, e))‖ * ‖X.energy.X (1, e)‖ else 0) ≤
      a * X.u * (B * Cmask + B) * ∑ f ∈ X.longs, ‖X.T.diff X.q f‖ := by
  let w (e f : EdgeOf G) := Real.exp (-X.T.placeDist
    (X.T.bondPlace e) (X.T.bondPlace f) / X.R)
  apply disabled_loss X.fine X.longs X.energy.mask (fun e => ‖X.T.diff X.q e‖)
    (fun e => ‖X.energy.zw (Sum.inl (1, e))‖) (fun e => ‖X.energy.X (1, e)‖)
    X.cut.root w a B Cmask X.u ha hB h.upos.le (fun _ => norm_nonneg _)
    (fun e he => ⟨norm_nonneg _, hz e he⟩)
    (fun e he => ⟨norm_nonneg _, fine_root_bound h hb hc e he⟩)
    (fun _ _ => Real.exp_nonneg _) (fun e he hm => mask_witness h e he hm)
  · intro f _
    have hh := rowAbs_of_col_weighted hb.root.kept hc (fun _ _ => dist_nonneg X.T _ _)
    have hcol := (hh f).1.sum_le_tsum X.fine (fun _ _ => norm_nonneg _)
    exact (by simpa only [kerT, Real.norm_eq_abs] using hcol.trans (hh f).2)
  · intro f _
    simpa only [w, show ∀ e : EdgeOf G, -X.T.placeDist (X.T.bondPlace e)
      (X.T.bondPlace f) / X.R = -(1 / X.R) * X.T.placeDist (X.T.bondPlace e)
      (X.T.bondPlace f) by intro e; ring] using hcount f

end SigmaModel.ObsEnergyLower
