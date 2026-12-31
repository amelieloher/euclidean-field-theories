module

public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Terms

/-!
# Jets of the area term (RegularPotentialJets, P2:L2643–2646)

The logarithm of the area of a fine site depends on the coordinate of that site only.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.RegularPotentialJets

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor

variable {K : Consts} {d : ℕ}

/-- The logarithm of the area of one fine site, as a function of the truncated coordinate. -/
@[expose] noncomputable def logArea (d : ℕ) (w : Amb d) : ℝ := Real.log (1 - ‖w‖ ^ 2)

private theorem logArea_smooth (d : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (logArea d) (Metric.ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  have h : 1 - ‖w‖ ^ 2 ≠ 0 := by
    have := pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
    exact (sub_pos.mpr this).ne'
  exact ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log h).contDiffWithinAt

private theorem cutCoord_smooth (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutCoord (d := d) χ τ) := by
  have he : cutCoord (d := d) χ τ = fun w => τ • cutMap χ (τ⁻¹ • w) := by
    funext w
    unfold cutCoord cutMap
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, ← div_eq_inv_mul, smul_comm,
      smul_smul τ, mul_inv_cancel₀ hτ.ne', one_smul]
  rw [he]
  exact ((cutMap_smooth _).comp (contDiff_id.const_smul _)).const_smul _

private theorem logArea_cut_smooth (P : Pt K d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => logArea d (cutCoord P.D.trunc P.D.tests.τ w)) := by
  have hτ : 0 < P.τ := P.τ_pos
  have hτ16 : P.τ ≤ 1 / 16 := P.τ_le
  refine contDiffOn_univ.mp ((logArea_smooth d).comp
    (cutCoord_smooth P.D.trunc hτ).contDiffOn fun w _ => ?_)
  have h : ‖cutCoord P.D.trunc P.D.tests.τ w‖ ≤ P.τ / 16 := norm_cutCoord_le _ hτ w
  rw [mem_ball_zero_iff]
  linarith

theorem logArea_uu_smooth (P : Pt K d) (x : P.g.X) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => logArea d (P.uu x p)) :=
  (logArea_cut_smooth P).comp (P.read x).contDiff

/-- A jet of the area of the site `x` vanishes unless all directions are at `x`. -/
private theorem logArea_jet_zero (P : Pt K d) (x : P.g.X) {a : ℕ} (w : Fin a → P.Par)
    (i : Fin a) (hi : P.read x (w i) = 0) :
    iteratedFDeriv ℝ a (fun p => logArea d (P.uu x p)) P.p₀ w = 0 := by
  have htop : ((a : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hcr : iteratedFDeriv ℝ a
        ((fun w => logArea d (cutCoord P.D.trunc P.D.tests.τ w)) ∘ P.read x) P.p₀ =
      (iteratedFDeriv ℝ a (fun w => logArea d (cutCoord P.D.trunc P.D.tests.τ w))
        (P.read x P.p₀)).compContinuousLinearMap fun _ => P.read x :=
    (P.read x).iteratedFDeriv_comp_right
      (f := fun w => logArea d (cutCoord P.D.trunc P.D.tests.τ w))
      ((logArea_cut_smooth P).of_le htop) P.p₀ le_rfl
  change iteratedFDeriv ℝ a
    ((fun w => logArea d (cutCoord P.D.trunc P.D.tests.τ w)) ∘ P.read x) P.p₀ w = 0
  rw [hcr, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ContinuousMultilinearMap.map_coord_zero _ i hi

/-- The jets of order one to eight of a composition with a smooth function. -/
theorem jet_comp_bound {E α F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : JetData E α) (z : α) {g : F → ℝ} {f : E → F}
    {W : Set F} (hW : IsOpen W) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W) (hfp : f Q.p ∈ W) {Cf Γ : ℝ}
    (hΓ : 0 ≤ Γ) (hb : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k g (f Q.p)‖ ≤ Γ) (hf : Q.Bd z 8 f 0 Cf 0)
    (a : ℕ) (ha : 1 ≤ a) (haN : a ≤ 8) (J : Fin a → Fin Q.m) :
    ‖Q.jet (fun p => g (f p)) J‖ ≤ JetData.compConst 8 Γ Cf * Q.τ ^ ((0 : ℤ) - a) := by
  have h := JetData.DJ_comp (Q := Q) (N := 8) (z := z) hW hg hf.smooth hfp hΓ hb hf.toDJ
    hf.nonneg le_rfl a ha haN J
  exact h.trans (mul_le_of_le_one_right
    (mul_nonneg (JetData.compConst_nonneg hΓ _) (zpow_pos Q.τ_pos _).le) (JetData.wt_le_one J))

private theorem logArea_jet_bound (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1),
    (t = P.τ ∨ (t = 1 ∧ ∀ i y, P.I i = .inl y → ‖euclidSite P.z y‖ < P.τ / 32)) →
    ∀ (x : P.g.X) (a : ℕ), 1 ≤ a → a ≤ 8 → ∀ J : Fin a → Fin P.m,
      ‖(scaled P t ht ht1).jet (fun p => logArea d (P.uu x p)) J‖ ≤ C * t ^ ((0 : ℤ) - a) := by
  obtain ⟨Cu, hCu, hu⟩ := uu_bd8 K d
  obtain ⟨Γ, hΓ, hb⟩ := JetData.compact_jets
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Amb d) 1))
    (isCompact_closedBall (0 : Amb d) (1/2))
    (Metric.closedBall_subset_ball (by norm_num)) (logArea_smooth d) 8
  have hcc : 0 ≤ JetData.compConst 8 Γ Cu := JetData.compConst_nonneg hΓ.le _
  refine ⟨JetData.compConst 8 Γ Cu, hcc, fun P t ht ht1 hcase x a ha haN J => ?_⟩
  have hux := hu P t ht ht1 hcase x
  have hmem : P.uu x P.p₀ ∈ Metric.closedBall (0 : Amb d) (1/2) := by
    have hτ : 0 < P.τ := P.τ_pos
    have hτ16 : P.τ ≤ 1 / 16 := P.τ_le
    have h : ‖P.uu x P.p₀‖ ≤ P.τ / 16 := norm_cutCoord_le _ hτ _
    rw [mem_closedBall_zero_iff]
    linarith
  exact jet_comp_bound (scaled P t ht ht1) (P.g.index x) Metric.isOpen_ball (logArea_smooth d)
    (Metric.closedBall_subset_ball (by norm_num) hmem) hΓ.le (fun k hk => hb _ hmem k hk) hux
    a ha haN J

private theorem areaTerm_eq (P : Pt K d) :
    areaTerm P = fun p => (2 * P.D.b)⁻¹ • ∑ x, logArea d (P.uu x p) := by
  funext p
  rw [smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  rfl

theorem areaTerm_smooth (P : Pt K d) : ContDiff ℝ (⊤ : ℕ∞) (areaTerm P) := by
  rw [areaTerm_eq]
  exact (ContDiff.sum fun x _ => logArea_uu_smooth P x).const_smul _

private theorem areaTerm_jet_eq (P : Pt K d) {a : ℕ} (w : Fin a → P.Par) :
    iteratedFDeriv ℝ a (areaTerm P) P.p₀ w =
      (2 * P.D.b)⁻¹ • ∑ x, iteratedFDeriv ℝ a (fun p => logArea d (P.uu x p)) P.p₀ w := by
  have htop : ((a : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hs (x : P.g.X) : ContDiffAt ℝ a (fun p => logArea d (P.uu x p)) P.p₀ :=
    ((logArea_uu_smooth P x).of_le htop).contDiffAt
  rw [areaTerm_eq]
  rw [iteratedFDeriv_const_smul_apply' (ContDiffAt.sum fun x _ => hs x),
    iteratedFDeriv_fun_sum_apply fun x _ => hs x]
  simp only [smul_apply, sum_apply]

/-- The jets of the area term: they are those of one fine site. -/
theorem areaTerm_jet (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1),
    (t = P.τ ∨ (t = 1 ∧ ∀ i y, P.I i = .inl y → ‖euclidSite P.z y‖ < P.τ / 32)) →
    1 ≤ P.D.b →
    ∀ a, 1 ≤ a → a ≤ 8 → ∀ J : Fin a → Fin P.m,
      ‖(scaled P t ht ht1).jet (areaTerm P) J‖ ≤ C * t ^ ((0 : ℤ) - a) ∧
      ((¬ ∃ x, ∀ i, P.I (J i) = .inl x) → (scaled P t ht ht1).jet (areaTerm P) J = 0) := by
  obtain ⟨C, hC, h⟩ := logArea_jet_bound K d
  refine ⟨C, hC, fun P t ht ht1 hcase hb a ha haN J => ?_⟩
  have hj : (scaled P t ht ht1).jet (areaTerm P) J =
      (2 * P.D.b)⁻¹ • ∑ x, (scaled P t ht ht1).jet (fun p => logArea d (P.uu x p)) J :=
    areaTerm_jet_eq P fun i => P.dir (J i)
  have hzero (x : P.g.X) (hx : ¬ ∀ i, P.I (J i) = .inl x) :
      (scaled P t ht ht1).jet (fun p => logArea d (P.uu x p)) J = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have h0 : P.read x (P.dir (J i)) = 0 := by
      by_contra h
      exact hi ((P.read_dir x (J i)).2 h)
    exact logArea_jet_zero P x (fun k => P.dir (J k)) i h0
  have hR : 0 ≤ C * t ^ ((0 : ℤ) - a) := mul_nonneg hC (zpow_pos ht _).le
  have hcoef : ‖(2 * P.D.b)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ (by linarith)
  constructor
  swap
  · intro hne
    rw [hj, Finset.sum_eq_zero fun x _ => hzero x fun h => hne ⟨x, h⟩, smul_zero]
  rw [hj, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans ?_
  by_cases hex : ∃ x, ∀ i, P.I (J i) = .inl x
  · obtain ⟨x₀, hx₀⟩ := hex
    rw [Finset.sum_eq_single x₀]
    · exact h P t ht ht1 hcase x₀ a ha haN J
    · intro x _ hx
      refine hzero x fun h => hx ?_
      have h1 := (hx₀ ⟨0, ha⟩).symm.trans (h ⟨0, ha⟩)
      exact (Sum.inl.inj h1).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun x _ => hzero x fun h => hex ⟨x, h⟩, norm_zero]
    exact hR

end SigmaModel.RegularPotentialJets
