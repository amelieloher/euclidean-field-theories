module

public import YMFlow.M3.Statements.Joint.FieldEnergyS
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Proofs.VacuumGraphs.Expand
public import YMFlow.M3.Proofs.VacuumGraphs.Assembly
public import YMFlow.M3.Proofs.VacuumGraphs.LogBound
public import YMFlow.Lib.Laplace.RQ19

/-!
# x.vacuumgraphs (B:19-43): `F₂(V)` is the sum of the connected vacuum graphs of order `β⁻¹`

For `V = exp B` near the flat field and its critical point `U = U_*(V)` (l.criticalfield) the library's `LapSetup`
gives the Laplace integral outside a neighbourhood of `U`, and `expand_lapI` its expansion with the coefficient
`graphSumT … 2` of `β⁻¹` (`expandAt`). `assemble` compares it with the expansion of `IsLaplaceCoeffs`.
-/

public section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Og Bg isOpen_Bg)
open YMFlow.Lib.Laplace (Comp zero_mem_Bg)

open YMFlow YMFlow.Lib.Laplace Metric Set
open scoped Classical

/-- Elements of `SU(N)` near `1` lie in the domain `Og` of the logarithm. -/
theorem exists_Og_small {N : ℕ} (hN : 0 < N) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ V : SU N, absSU V ≤ c₀ → V ∈ Og N := by
  obtain ⟨c₁, hc₁, h⟩ := exists_log_small (N := N) hN
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 (isOpen_Bg (N := N)) 0 zero_mem_Bg
  refine ⟨min c₁ (η / 4), lt_min hc₁ (by positivity), fun V hV => ?_⟩
  obtain ⟨h1, h2⟩ := h V (hV.trans (min_le_left _ _))
  have h3 : logSU V ∈ Bg N := hb (by
    rw [mem_ball_zero_iff]
    linarith [hV.trans (min_le_right _ _)])
  have h4 : expSU (logSU V) ∈ Og N := h3.2
  rwa [h1] at h4

/-- **The expansion of `-log laplaceIntV`** at a coarse field near the flat field. -/
theorem expandAt {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (Lc : ℕ+)
    {T : Type} {TT : ℕ+ → Type} (G : GaugeCond N T TT) (H : HaarChart N) {c' r₀ r₁ ρS cH cL sB δ : ℝ}
    (hc' : 0 < c') (θ : ContDiffBump (0 : Lie N))
    {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c' c')
      (kcSet K.b (K.fineSide Lc) N (2 * c')) r₀ r₁ ρS cH) (hθ : 2 * c' ≤ θ.rIn) (hcH : 0 < cH)
    (hH : 2 * c' < H.r) (hδ₀ : 2 * c' ≤ K.δ₀ / 4) (hδ : 2 * c' ≤ δ) (hcL : c' ≤ cL)
    (hlog : ∀ V : SU N, absSU V ≤ cL → expSU (logSU V) = V ∧ ‖logSU V‖ ≤ 2 * absSU V)
    (hOg : ∀ V : SU N, absSU V ≤ c' → V ∈ Og N)
    (hTV : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ sB) →
      (∀ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K (W 0) c' V U → ∀ e, absSU (U e) ≤ c' / 2) ∧
      ∀ U : Field (Torus (K.fineSide Lc)) (SU N), InLaplaceRegionT K c' U →
        _root_.YMFlow.M2.HessGeT (critHessT K (W 0) V U) cH)
    (hrep : (G.tgT (K.fineSide Lc)).IsRepOn (InCoarseT K.b (L := K.fineSide Lc)) fun x => InCellB K.b (liftPt x))
    {cg : ℝ} {Cg : ℕ → ℝ}
    (hon : IsGaugeCondOn (InCoarseT K.b (L := K.fineSide Lc)) (G.tgT (K.fineSide Lc)) δ cg Cg
      (G.onT (K.fineSide Lc)))
    {V : Field (Torus Lc) (SU N)} (hVs : ∀ f, absSU (V f) ≤ sB) (hVL : ∀ f, absSU (V f) ≤ cL)
    (hVr : ∀ f, absSU (V f) ≤ r₁ / 2) :
    ExpandAt K W Lc c' G H (-(Fintype.card (FreeLinkT K.b (K.fineSide Lc) N) : ℝ)) V := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hδp := K.δ₀_pos
  intro Lf U hUc
  obtain rfl : Lf = K.fineSide Lc := PNat.eq hUc.1
  obtain ⟨hhalf, hhess⟩ := hTV V hVs
  have hUa := hhalf U hUc
  have hUl : ∀ e, ‖logSU (U e)‖ ≤ c' := fun e => by
    have := (hlog (U e) (by linarith [hUa e])).2
    linarith [hUa e]
  set B : Field (Torus Lc) (Lie N) := fun f => logSU (V f)
  have hVB : expField B = V := funext fun f => (hlog (V f) (hVL f)).1
  have hr₁ : 0 ≤ r₁ := (S.hr₀.trans S.hr).le
  have hB : B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r₁ := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hr₁).2 fun f => ?_
    linarith [(hlog (V f) (hVL f)).2, hVr f]
  -- the gauge condition at `U`
  haveI : Finite (Comp (G.tgT (K.fineSide Lc))) := comp_finite (Lc := Lc) rfl hrep
  haveI : Fintype (Comp (G.tgT (K.fineSide Lc))) := Fintype.ofFinite _
  obtain ⟨hk1, hk2, -⟩ := hon U fun p => by
    have := YMFlow.Lib.Resolvent.absSU_hol_le hN U hUa p
    linarith
  have hil := inv_left (b := K.b) (tg := G.tgT (K.fineSide Lc)) (G := G.onT (K.fineSide Lc)) (U := U)
    fun φ φ' h h' => by convert hk1 φ φ' h h'
  have hir := inv_right (b := K.b) (tg := G.tgT (K.fineSide Lc)) (G := G.onT (K.fineSide Lc)) (U := U)
    fun τ τ' h h' => by convert hk2 τ τ' h h'
  have σ := Fintype.equivOfCardEq (card_eq_of_inv hir hil)
  have hcrit := hUc.2.2
  have hess := hhess U hUc.2.1
  rw [← hVB] at hcrit hess
  obtain ⟨A₁, A₀, C, s₁, hs₁, h⟩ := expand_lapI K W (tg := G.tgT (K.fineSide Lc)) (G := G.onT (K.fineSide Lc))
    H θ (a := c' / 2) S hθ hB hUc.2.1.1 (fun e => hOg _ (by linarith [hUa e])) (fun e => by linarith [hUl e])
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => by linarith [hUl e]) (fun e => by linarith [hUl e])
    (by linarith) hUa (by linarith) hcrit hcH hess σ hir
  refine ⟨A₁, A₀, C, s₁, hs₁, fun s hs hss => ?_⟩
  have hI := lapI_eq_laplaceIntV H K W (W 0) rfl Lc θ hc'.le le_rfl hH hδ₀ hθ
    (fun V hV => ⟨logSU V, by linarith [(hlog V (hV.trans hcL)).2], (hlog V (hV.trans hcL)).1⟩) B hs
  have := h s hs hss
  rw [hI, hVB] at this
  exact this

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.CriticalField.Stmt N ε K) → (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧ _root_.YMFlow.Facts.Haar.ChartStmt N) → _root_.YMFlow.M3.VacuumGraphs.Stmt N ε K := by
  intro N ε K hCF _ q hq Fd W Lc F hF T TT G hG H
  have hN : 0 < N := by have := K.two_le_N; omega
  have hδp := K.δ₀_pos
  have hHr := H.r_pos
  obtain ⟨-, cF, hcF, -, hFE⟩ := hF
  obtain ⟨cC, hcC, -, hCr⟩ := hCF.2 q (by omega) Fd
  obtain ⟨cL, hcL, hlog⟩ := exists_log_small (N := N) hN
  obtain ⟨cO, hcO, hOg⟩ := exists_Og_small (N := N) hN
  obtain ⟨δ, cg, hδ, -, Cg, -, -, hGT, -⟩ := hG
  refine ⟨min (min cF cC) (min (min cL cO) (min (H.r / 8) (min (K.δ₀ / 32) (δ / 2)))),
    by positivity, fun c' hc' hcc => ?_⟩
  simp only [le_min_iff] at hcc
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6, k7⟩ := hcc
  obtain ⟨sB, hsB, hBody⟩ := hCr c' hc' k2
  obtain ⟨⟨cH, hcH, -, -, hTor, -, -⟩, -, -⟩ := hBody sB hsB le_rfl
  obtain ⟨hTV, hTsm⟩ := hTor Lc (K.fineSide Lc) rfl
  have hW0 : Fd.Winf 0 = W 0 := rfl
  rw [hW0] at hTV hTsm
  obtain ⟨θ, cc, r₀, r₁, S, hθ, -⟩ := exists_lapSetup H K W (W 0) Lc hc' (by linarith) (by linarith)
    (η := cL) (fun V hV => (hlog V hV).1) (by linarith) hsB hcH (fun V hV => (hTV V hV).1)
    (fun V hV => (hTV V hV).2.1) (fun V hV => (hTV V hV).2.2.2) hTsm
  have hr₁ : 0 < r₁ := S.hr₀.trans S.hr
  obtain ⟨hrep, hon, -⟩ := hGT (K.fineSide Lc) ⟨(Lc : ℕ), rfl⟩
  refine assemble (Lf₀ := K.fineSide Lc) (U₀ := 1) (G := G) (H := H) (c₁ := min sB (min cL (r₁ / 2)))
    (D := -(Fintype.card (FreeLinkT K.b (K.fineSide Lc) N) : ℝ)) hN
    (hFE c' hc' k1) (by positivity) (fun V hV => ?_) (isCriticalT_one H K (W 0) Lc hc'.le)
  exact expandAt K W Lc G H hc' θ S hθ hcH (by linarith) (by linarith) (by linarith) k3 hlog
    (fun V hV => hOg V (hV.trans k4)) (fun V hV => ⟨(hTV V hV).2.1, (hTV V hV).2.2.1⟩) hrep hon
    (fun f => (hV f).trans (min_le_left _ _))
    (fun f => (hV f).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (fun f => (hV f).trans ((min_le_right _ _).trans (min_le_right _ _)))

end YMFlow.M3.Proofs.VacuumGraphs
