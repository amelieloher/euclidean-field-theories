module

public import YMFlow.M3.Proofs.Graphs.InvLoc
public import YMFlow.Lib.Graphs.RAA3

/-!
# x.graphs, stage 3h: the clauses of a gauge condition on one lattice, for the orthogonal and the tree gauge
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow
open scoped Classical ContDiff ENNReal

variable {N : ℕ} {R : Type} [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R]

/-- The constants of both kernels. -/
noncomputable def condC (q : ℝ) (M M' : ℕ → ℝ) (l : ℕ) : ℝ := (M l + M' l) * absC q l

/-- The clauses of `IsGaugeCondOn` from the algebraic ones and the geometric approximations. -/
theorem condOn_of {T : Type} {coarse : Pt R → Prop} {tg : GaugeTarget R N T} {G : GaugeKernels R N T} {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hR : SumE R) {M M' : ℕ → ℝ} (hM : ∀ l, 0 ≤ M l) (hM' : ∀ l, 0 ≤ M' l) (δ : ℝ)
    (h1 : ∀ (U : Field R (SU N)) (φ φ' : Pt R × LieIdx N), ¬ coarse φ.1 → ¬ coarse φ'.1 →
      ∑' τ : T, (if tg.comp τ then G.inv U φ τ * ∑' i : Link R × LieIdx N, G.k U τ i * gaugeDKer U 0 i φ'
        else 0) = if φ = φ' then 1 else 0)
    (h2 : ∀ (U : Field R (SU N)) (τ τ' : T), tg.comp τ → tg.comp τ' →
      ∑' φ : Pt R × LieIdx N, (if coarse φ.1 then 0 else
        (∑' i : Link R × LieIdx N, G.k U τ i * gaugeDKer U 0 i φ) * G.inv U φ τ') = if τ = τ' then 1 else 0)
    (h3 : ∀ (U : Field R (SU N)) (g : Gauge R N) (τ : T) (i : Link R × LieIdx N), tg.comp τ →
      G.k (gaugeAct g U) τ i = ∑' τ' : T, if tg.comp τ' then ∑ γ', tg.rep g τ τ' * G.k U τ' (i.1, γ') *
        adSUMat (g i.1.1)⁻¹ γ' i.2 else 0)
    (h4 : ∀ (U : Field R (SU N)) (v : Pt R), coarse v → ∀ (τ : T) (i : Link R × LieIdx N),
      G.k (translate v U) τ i = G.k U (tg.shift v τ) ((i.1.1 + v, i.1.2), i.2))
    (hk : ∀ (U : Field R (SU N)) (τ : T) (i : Link R × LieIdx N),
      Loc q M i.1.1 (tg.site τ) fun A : AF R N => G.k (expMul (fun e => A e) U) τ i)
    (hi : ∀ (U : Field R (SU N)) (φ : Pt R × LieIdx N) (τ : T),
      Loc q M' φ.1 (tg.site τ) fun A : AF R N => G.inv (expMul (fun e => A e) U) φ τ) :
    IsGaugeCondOn coarse tg δ (ratC q) (condC q M M') G := by
  intro U _
  refine ⟨h1 U, h2 U, h3 U, h4 U, fun τ i => ?_, fun φ τ => ?_, fun l Ad τ i => ?_, fun l Ad φ τ => ?_,
    fun l es α τ i => ?_, fun l es α φ τ => ?_⟩
  · exact (contDiff_omega_iff_analyticOnNhd.1 (hk U τ i).contDiff) 0 (Set.mem_univ _)
  · exact (contDiff_omega_iff_analyticOnNhd.1 (hi U φ τ).contDiff) 0 (Set.mem_univ _)
  · exact Loc.sums (F := fun A => G.k (expMul A U) τ i) hq hq1 hM hR (hk U τ i) l Ad
  · exact Loc.sums (F := fun A => G.inv (expMul A U) φ τ) hq hq1 hM' hR (hi U φ τ) l Ad
  · refine (Loc.decay (F := fun A => G.k (expMul A U) τ i) hq hq1 hM (hk U τ i) es α
      (Matrix.vecCons (tg.site τ, (0 : Dir)) (Matrix.vecCons i.1 es)) fun s => ?_).trans ?_
    · refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun r => ?_) s) s
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, rfl⟩)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hM' l)) (absC_nonneg q l))
        (Real.exp_nonneg _)
  · refine (Loc.decay (F := fun A => G.inv (expMul A U) φ τ) hq hq1 hM' (hi U φ τ) es α
      (Matrix.vecCons (φ.1, (0 : Dir)) (Matrix.vecCons (tg.site τ, (0 : Dir)) es)) fun s => ?_).trans ?_
    · refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun r => ?_) s) s
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨r, rfl⟩)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hM l)) (absC_nonneg q l))
        (Real.exp_nonneg _)

/-! ## The covariance of the kernel of `𝒟` -/

theorem adSUMat_inv_apply (g : SU N) (α β : LieIdx N) : adSUMat g⁻¹ α β = adSUMat g β α := by
  rw [← YMFlow.Lib.SUChart.adSUMat_transpose]; rfl

omit [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] in
theorem gaugeDKer_gauge (U : Field R (SU N)) (g : Gauge R N) (e : Link R) (γ : LieIdx N) (x : Pt R) (α : LieIdx N) :
    gaugeDKer (gaugeAct g U) 0 (e, γ) (x, α) =
      ∑ β, ∑ γ', adSUMat (g x) α β * gaugeDKer U 0 (e, γ') (x, β) * adSUMat (g e.1)⁻¹ γ' γ := by
  have h1 : ∑ β, ∑ γ', adSUMat (g x) α β * gaugeDKer U 0 (e, γ') (x, β) * adSUMat (g e.1)⁻¹ γ' γ =
      (adSUMat (g e.1) * (Matrix.of fun γ' β => gaugeDKer U 0 (e, γ') (x, β)) * adSUMat (g x)⁻¹) γ α := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [adSUMat_inv_apply, adSUMat_inv_apply, Matrix.of_apply]
    ring
  have h2 : (Matrix.of fun γ' β => gaugeDKer U 0 (e, γ') (x, β) : LieEnd N) =
      (if e.tgt = x then adSUMat (U e) else 0) - if e.1 = x then 1 else 0 := by
    funext γ' β
    rw [Matrix.of_apply, gaugeDKer_zero, Matrix.sub_apply]
    congr 1
    · split_ifs <;> rfl
    · by_cases h : e.1 = x <;> simp [h, Matrix.one_apply]
  rw [h1, h2, gaugeDKer_zero, mul_sub, sub_mul, Matrix.sub_apply]
  congr 1
  · by_cases h : e.tgt = x
    · subst h
      rw [if_pos rfl, if_pos rfl, ← YMFlow.Lib.SUChart.adSUMat_mul, ← YMFlow.Lib.SUChart.adSUMat_mul]; rfl
    · rw [if_neg h, if_neg h]; simp
  · by_cases h : e.1 = x
    · subst h
      rw [if_pos rfl, mul_one, ← YMFlow.Lib.SUChart.adSUMat_mul, mul_inv_cancel, YMFlow.Lib.SUChart.adSUMat_one,
        Matrix.one_apply]
      simp
    · rw [if_neg h, if_neg fun h' => h h'.1]; simp

omit [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] in
theorem gaugeDKer_translate (U : Field R (SU N)) (v : Pt R) (i : Link R × LieIdx N) (τ : Pt R × LieIdx N) :
    gaugeDKer (translate v U) 0 i τ = gaugeDKer U 0 ((i.1.1 + v, i.1.2), i.2) (τ.1 + v, τ.2) := by
  rw [gaugeDKer_zero, gaugeDKer_zero]
  have e1 : Link.tgt ((i.1.1 + v, i.1.2) : Link R) = i.1.tgt + v := by
    show i.1.1 + v + unit i.1.2 = i.1.1 + unit i.1.2 + v
    abel
  simp only [e1, add_left_inj, translate]

/-! ## The two gauges -/

variable {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D) [Nontrivial (CV N)]

theorem condOn_ortho (hR : SumE R) (hc1 : CoordAbs.cabs (1 : R) ≤ 1) (δ : ℝ) :
    IsGaugeCondOn coarse (ptTarget (N := N) coarse id) δ (ratC (rateO D)) (condC (rateO D) (kM N) (oM N D))
      ⟨fun U τ i => gaugeDKer U 0 i τ, c.invO⟩ := by
  refine condOn_of (rateO_pos D) (rateO_lt D) hR kM_nonneg (oM_nonneg N D) δ (fun U φ φ' _ hφ' => ?_)
    (fun U τ τ' hτ _ => ?_) (fun U g τ i hτ => ?_) (fun U v _ τ i => gaugeDKer_translate U v i τ)
    (fun U τ i => loc_D hc1 (rateO_pos D) U i τ) (fun U φ τ => loc_invO c hc1 U φ τ)
  · refine Eq.trans ?_ ((Cel.invO_left c U φ φ' hφ').tsum_eq.trans ?_)
    · refine tsum_congr fun τ => ?_
      simp only [ptTarget, DDk]
    · congr
  · refine Eq.trans ?_ ((c.invO_right U τ τ' hτ).tsum_eq.trans ?_)
    · refine tsum_congr fun τ => ?_
      simp only [DDk]
    · congr
  · obtain ⟨e, γ⟩ := i
    obtain ⟨x, α⟩ := τ
    have h := hasSum_pt x fun β => ∑ γ', adSUMat (g x) α β * gaugeDKer U 0 (e, γ') (x, β) * adSUMat (g e.1)⁻¹ γ' γ
    refine (gaugeDKer_gauge U g e γ x α).trans (h.tsum_eq.symm.trans (tsum_congr fun τ' => ?_))
    obtain ⟨y, β⟩ := τ'
    by_cases hxy : x = y
    · subst hxy
      have hτ' : (ptTarget (N := N) coarse id).comp (x, β) := hτ
      rw [if_pos rfl, if_pos hτ']
      simp only [ptTarget, id, if_true]
    · rw [if_neg hxy]
      split_ifs
      · simp only [ptTarget, if_neg hxy, zero_mul, Finset.sum_const_zero]
      · rfl

theorem condOn_tree (hR : SumE R) (hc1 : CoordAbs.cabs (1 : R) ≤ 1) (δ : ℝ)
    {k : Field R (SU N) → Link R × LieIdx N → Link R × LieIdx N → ℝ} (hk : ∀ U τ i, k U τ i = if τ = i then 1 else 0) :
    IsGaugeCondOn coarse (treeTarget (N := N) tree) δ (ratC (1 / 2)) (condC (1 / 2) (kM N) (tM N D))
      ⟨k, c.invT⟩ := by
  obtain rfl : k = fun _ τ i => if τ = i then 1 else 0 := by
    funext U τ i
    exact hk U τ i
  have hD : ∀ (U : Field R (SU N)) (τ : Link R × LieIdx N) (φ : Pt R × LieIdx N),
      ∑' i : Link R × LieIdx N, (if τ = i then (1 : ℝ) else 0) * gaugeDKer U 0 i φ = gaugeDKer U 0 τ φ := by
    intro U τ φ
    rw [tsum_eq_single τ fun i hi => by rw [if_neg hi.symm, zero_mul], if_pos rfl, one_mul]
  refine condOn_of (by norm_num) (by norm_num) hR kM_nonneg (tM_nonneg N D) δ (fun U φ φ' _ hφ' => ?_)
    (fun U τ τ' hτ hτ' => ?_) (fun U g τ i hτ => ?_) (fun U v _ τ i => ?_)
    (fun U τ i => ?_) (fun U φ τ => loc_invT c hc1 U φ τ)
  · refine Eq.trans ?_ ((Cel.invT_left c U φ φ' hφ').tsum_eq.trans ?_)
    · refine tsum_congr fun τ => ?_
      simp only [treeTarget, ← hD U τ φ']
    · congr
  · refine Eq.trans ?_ ((c.invT_right U τ τ' hτ hτ').tsum_eq.trans ?_)
    · refine tsum_congr fun φ => ?_
      rw [← hD U τ φ]
    · congr
  · obtain ⟨e, γ⟩ := i
    obtain ⟨f, α⟩ := τ
    have h := hasSum_pt f fun β => ∑ γ', adSUMat (g f.1) α β * (if (f, β) = (e, γ') then 1 else 0) *
      adSUMat (g e.1)⁻¹ γ' γ
    have e1 : (if (f, α) = (e, γ) then (1 : ℝ) else 0) = ∑ β, ∑ γ', adSUMat (g f.1) α β *
        (if (f, β) = (e, γ') then 1 else 0) * adSUMat (g e.1)⁻¹ γ' γ := by
      by_cases hfe : f = e
      · subst hfe
        have e2 : (adSUMat (g f.1) * adSUMat (g f.1)⁻¹) α γ = if α = γ then 1 else 0 := by
          rw [← YMFlow.Lib.SUChart.adSUMat_mul, mul_inv_cancel, YMFlow.Lib.SUChart.adSUMat_one, Matrix.one_apply]
        rw [Matrix.mul_apply] at e2
        simp [e2]
      · simp [hfe]
    refine e1.trans (h.tsum_eq.symm.trans (tsum_congr fun τ' => ?_))
    obtain ⟨f', β⟩ := τ'
    by_cases hff : f = f'
    · subst hff
      have hτ' : (treeTarget (N := N) tree).comp (f, β) := hτ
      rw [if_pos rfl, if_pos hτ']
      simp only [treeTarget, if_true]
    · rw [if_neg hff]
      split_ifs
      · simp only [treeTarget, if_neg hff, zero_mul, Finset.sum_const_zero]
      · rfl
  · have e1 : (τ = i) ↔ (treeTarget (N := N) tree).shift v τ = ((i.1.1 + v, i.1.2), i.2) := by
      obtain ⟨⟨x, μ⟩, α⟩ := τ
      obtain ⟨⟨y, ν⟩, β⟩ := i
      simp only [treeTarget, Prod.mk.injEq, add_left_inj]
    simp only [e1]
  · refine Loc.of_local (by norm_num) contDiff_const (fun _ _ _ => rfl) (fun hxy _ => if_neg fun h => ?_) fun l => ?_
    · rw [h, show (treeTarget (N := N) tree).site i = i.1.1 from rfl, YMFlow.Lib.Poly.pdist_self'] at hxy
      omega
    · have h0 := (repC N).ad.opNorm_nonneg
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [norm_iteratedFDeriv_zero, kM]
        show ‖(if τ = i then (1 : ℝ) else 0)‖ ≤ _
        split_ifs <;> simp
      · rw [iteratedFDeriv_const_of_ne hl.ne']
        simpa using kM_nonneg (N := N) l

end YMFlow.M3.Proofs.Graphs
