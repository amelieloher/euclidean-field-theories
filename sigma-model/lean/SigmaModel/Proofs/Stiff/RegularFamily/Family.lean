module

public import SigmaModel.Proofs.Stiff.RegularFamily.Quadratic
public import SigmaModel.Proofs.Stiff.RegularFamily.Hessian
public import SigmaModel.Proofs.Euclid.Cumulants.JetProducts

/-! # The Euclidean family of RegularFamily (P2:L2465, P2:L2635, P2:L2643). -/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity
open scoped Matrix

namespace SigmaModel.RegularFamily

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}

local notation "P" => (g.Y × Fin (d+1) → ℝ)
local notation "Z" => EuclidCoords g.X d

/-- Geometric and smoothness inputs shared by the three pieces of the potential. -/
structure FamilyInput (S : LocalChart D V) (E : Frame d g.X) : Prop where
  frame : Stiff.IsFrame (D.pred V) E
  dim_pos : 0 < d
  tau_pos : 0 < D.tests.τ
  tau_lt : D.tests.τ < 1
  domain : S.FineDomain E
  smoothU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  smoothZ : Hist.SmoothOn D.Z D.HistoryDomain
  positiveZ : ∀ r ∈ D.HistoryDomain, 0 < D.Z r
  symmetric : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K
  centres : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (LocalChart.centre (D := D) (V := V) E x) S.U
  small_centres : ∀ t ∈ S.U, ∀ x, ‖LocalChart.centre (D := D) (V := V) E x t‖ ≤ 1/4
  valid : D.tests.Valid

@[expose] def optionalSites (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (N : Option ℕ) (t : P) (z : Z) : ℝ :=
  match N with
  | none => 0
  | some m => familySites D V E m t z

private theorem sites_bounds {S : LocalChart D V} {E : Frame d g.X} (H : FamilyInput S E)
    (N : Option ℕ) (hN : ∀ m, N = some m → 1 ≤ m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (optionalSites D V E N)) (S.U ×ˢ univ) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S.U, ∀ z : Z,
      ‖iteratedFDeriv ℝ 2 (optionalSites D V E N t) z‖ ≤ C) ∧
    ∀ t : P, ∀ r : ℝ, 0 < r → Metric.closedBall t (2*r) ⊆ S.U →
      ∃ G : P × Z → ℝ, G.HasTemperateGrowth ∧
        ∀ s ∈ Metric.closedBall t r, ∀ z, G (s,z) = optionalSites D V E N s z := by
  cases N with
  | none =>
    refine ⟨contDiffOn_const, ⟨0, le_rfl, fun _ _ z => ?_⟩, fun _ _ _ _ => ?_⟩
    · change ‖iteratedFDeriv ℝ 2 (fun _ : Z => (0 : ℝ)) z‖ ≤ 0
      simp
    · exact ⟨fun _ => 0, Function.HasTemperateGrowth.const _, fun _ _ _ => rfl⟩
  | some m =>
    obtain ⟨_, hk, hζ, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := H.valid
    have hp := penDensity_density D.tests D.penCut hζ (mul_pos hk hδ)
    have hw := wallDensity_density D.tests H.valid D.wallCut (hN m rfl)
    exact ⟨S.sites_smooth H.centres H.small_centres hp hw,
      S.sites_hess hp hw H.small_centres,
      fun t r hr hsub => S.sites_extension H.centres H.small_centres hp hw t hr hsub⟩

private theorem contDiff_slice {U : Set P} {F : P → Z → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ)) {t : P} (ht : t ∈ U) :
    ContDiff ℝ (⊤ : ℕ∞) (F t) :=
  contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun (_ : Z) _ => ⟨ht, trivial⟩))

private theorem hess_bound {f : Z → ℝ} (hf : ContDiff ℝ 2 f) (z : Z) (c e : EuclidCoord g.X d) :
    |euclidHess f z c e| ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
  rw [euclidHess_eq_fderiv2 hf]
  have h := (iteratedFDeriv ℝ 2 f z).le_opNorm
    ![Pi.single e (1 : ℝ), Pi.single c 1]
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
  simpa [Pi.norm_single, Real.norm_eq_abs] using h

private theorem ball_for_chart {U : Set P} (hU : IsOpen U) {t : P} (ht : t ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall t (2*r) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t ht
  exact ⟨ε/3, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩

private theorem mixed_growth {U : Set P} (hU : IsOpen U) {R Q : P → Z → ℝ}
    (hR : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry R) (U ×ˢ univ))
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Q) (U ×ˢ univ))
    (hSat : ∀ (K : Set P), IsCompact K → K ⊆ U → ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ K, ∀ z, ‖iteratedFDeriv ℝ n (Function.uncurry R) (t,z)‖ ≤ C)
    (hExt : ∀ (t : P) (r : ℝ), 0 < r → Metric.closedBall t (2*r) ⊆ U →
      ∃ G : P × Z → ℝ, G.HasTemperateGrowth ∧
        ∀ s ∈ Metric.closedBall t r, ∀ z, G (s,z) = Q s z) :
    EuclidParamTest U (fun t z => R t z + Q t z) := by
  refine ⟨hU, hR.add hQ, fun t ht => ?_⟩
  obtain ⟨r, hr, hsub⟩ := ball_for_chart hU ht
  have hs : Metric.closedBall t r ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hsub
  obtain ⟨G, hG, hEq⟩ := hExt t r hr hsub
  refine ⟨r, hr, Metric.ball_subset_closedBall.trans hs, fun L => ?_⟩
  obtain ⟨CR, hCR, bR⟩ := hSat _ (isCompact_closedBall t r) hs L.length
  obtain ⟨CQ, k, hCQ, bQ⟩ := joint_bounds_of_extension hG t r
    (fun u hu z => hEq u (Metric.ball_subset_closedBall hu) z) L.length
  refine ⟨CR + CQ, k, add_nonneg hCR hCQ, fun u hu z => ?_⟩
  have huc := Metric.ball_subset_closedBall hu
  have hp : (u,z) ∈ U ×ˢ (univ : Set Z) := ⟨hs huc, trivial⟩
  have hnb := (hU.prod isOpen_univ).mem_nhds hp
  refine (mixed_le_iterated hU (hR.add hQ) L hp.1 z).trans ?_
  change ‖iteratedFDeriv ℝ L.length
    (fun p : P × Z => Function.uncurry R p + Function.uncurry Q p) (u,z)‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply ((hR.contDiffAt hnb).of_le (by simp))
    ((hQ.contDiffAt hnb).of_le (by simp)), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((bR u huc z).trans ?_) (bQ u hu z))
  exact le_mul_of_one_le_right hCR (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))

private theorem paramTest_congr {U : Set P} {F G : P → Z → ℝ} (hF : EuclidParamTest U F)
    (he : ∀ t ∈ U, ∀ z, F t z = G t z) : EuclidParamTest U G := by
  refine ⟨hF.1, hF.2.1.congr (fun p hp => (he p.1 hp.1 p.2).symm), fun t ht => ?_⟩
  obtain ⟨r, hr, hsub, hb⟩ := hF.2.2 t ht
  refine ⟨r, hr, hsub, fun L => ?_⟩
  obtain ⟨C, k, hC, hb⟩ := hb L
  refine ⟨C, k, hC, fun s hs z => ?_⟩
  rw [← EuclidCumulants.mixed_congr hF.1 he L s (hsub hs) z]
  exact hb s hs z

theorem family_on_chart {S : LocalChart D V} {E : Frame d g.X} (H : FamilyInput S E)
    (N : Option ℕ) (hN : ∀ m, N = some m → 1 ≤ m) {γ : ℝ}
    (hpot : ∀ t ∈ S.U, EuclidPotential (D.ambientFamily V E N t) γ) :
    EuclidFamily S.U (D.ambientFamily V E N) γ := by
  let R := fun t z => core D V E N t (cutField D z)
  let Q := familyQuad D V E
  let T := optionalSites D V E N
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry R) (S.U ×ˢ univ) :=
    S.core_smooth H.frame N H.tau_pos H.tau_lt H.domain H.smoothU H.smoothZ H.positiveZ
  have hQ := S.quad_smooth H.frame
  obtain ⟨hT, ⟨CT, hCT, bT⟩, hTE⟩ := sites_bounds H N hN
  obtain ⟨CQ, hCQ, bQ⟩ := S.quad_hess H.frame H.symmetric
  have hSat (K : Set P) (hK : IsCompact K) (hKU : K ⊆ S.U) (n : ℕ) :=
    saturated_iterated_bound (F := R) (show 0 ≤ D.tests.τ / 16 by linarith [H.tau_pos])
      H.dim_pos S.isOpen hK hKU hR
      (fun s _ z w h => congrArg (core D V E N s) (cut_saturated D H.tau_pos z w h)) n
  have hExt (t : P) (r : ℝ) (hr : 0 < r) (hsub : Metric.closedBall t (2*r) ⊆ S.U) :
      ∃ G : P × Z → ℝ, G.HasTemperateGrowth ∧
        ∀ s ∈ Metric.closedBall t r, ∀ z, G (s,z) = Q s z + T s z := by
    obtain ⟨GQ, hGQ, hEQ⟩ := S.quad_extension H.frame t hr hsub
    obtain ⟨GT, hGT, hET⟩ := hTE t r hr hsub
    exact ⟨fun p => GQ p + GT p, hGQ.add hGT, fun s hs z =>
      congrArg₂ (· + ·) (hEQ s hs z) (hET s hs z)⟩
  have hEq (t : P) (ht : t ∈ S.U) (z : Z) :
      D.ambientFamily V E N t z = R t z + (Q t z + T t z) :=
    (family_decomposition S E N ht z).trans (add_assoc _ _ _)
  have htest := paramTest_congr
    (mixed_growth (Q := fun t z => Q t z + T t z) S.isOpen hR (hQ.add hT) hSat hExt)
    (fun t ht z => (hEq t ht z).symm)
  refine ⟨htest, hpot, fun t ht => ?_⟩
  obtain ⟨r, hr, hsub⟩ := ball_for_chart S.isOpen ht
  have hs : Metric.closedBall t r ⊆ S.U :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hsub
  obtain ⟨CR, _, bR⟩ := hSat _ (isCompact_closedBall t r) hs 2
  refine ⟨r, CR + (CQ + CT), hr, Metric.ball_subset_closedBall.trans hs, fun u hu z c e => ?_⟩
  have huu := Metric.ball_subset_closedBall hu
  have hu' := hs huu
  have hw := contDiff_slice htest.2.1 hu'
  have hr2 := contDiff_slice hR hu'
  have hq2 := contDiff_slice hQ hu'
  have ht2 := contDiff_slice hT hu'
  refine (hess_bound (hw.of_le (by simp)) z c e).trans ?_
  rw [funext (hEq u hu'), fun_iteratedFDeriv_add_apply (hr2.contDiffAt.of_le (by simp))
    ((hq2.add ht2).contDiffAt.of_le (by simp)),
    fun_iteratedFDeriv_add_apply (hq2.contDiffAt.of_le (by simp)) (ht2.contDiffAt.of_le (by simp))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans
    (add_le_add (bQ u hu' z) (bT u hu' z))))
  exact (slice_second_le ((hR.contDiffAt ((S.isOpen.prod isOpen_univ).mem_nhds
    (show (u,z) ∈ S.U ×ˢ (univ : Set Z) from ⟨hu', trivial⟩))).of_le (by simp))).trans (bR u huu z)

end
end SigmaModel.RegularFamily

