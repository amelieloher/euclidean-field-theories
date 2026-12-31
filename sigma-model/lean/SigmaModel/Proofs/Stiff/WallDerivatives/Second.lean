module

public import SigmaModel.Proofs.Stiff.WallDerivatives.Jet
public import SigmaModel.Proofs.Stiff.WallDerivatives.Sums
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# ConditionalWallDerivatives: the moments of the mixed jets

P2:L2559–2562. A site term has a nonzero derivative only on the tail event of its site, so
Hölder and the penalty moment give the exponential smallness in the strength.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor ConditionalConvexity

variable {K : Consts} {d : ℕ}

/-- The sum of the site weights over fine and coarse sites is uniform in the grid. -/
theorem site_sums (a : ℝ) (ha : 0 < a) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ g : Grid, g.L = L → g.Legal → ∀ y : g.Y,
      (∑ x : g.X, Real.exp (-a * siteDist (g.index x) y)) ≤ M ∧
      (∑ c : g.X ⊕ g.Y, Real.exp (-a * siteDist (blockLabel g c) y)) ≤ M := by
  obtain ⟨B, hB, h⟩ := CompactLocalCentres.exp_siteDist_sum ha
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨((L : ℝ)+1)^2 * B + B, by positivity, fun g hgL hg y => ?_⟩
  have hY : ∑ Y : g.Y, Real.exp (-a * siteDist Y y) ≤ B := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun Y _ => ?_) (h g.coarse y)
    rw [Bg.PathGeometry.dist_comm]
  have hX : ∑ x : g.X, Real.exp (-a * siteDist (g.index x) y) ≤ ((L : ℝ)+1)^2 * B := by
    refine (ConditionalTaylor.sum_block_le g hg (fun Y => Real.exp (-a * siteDist Y y))
      fun _ => Real.exp_nonneg _).trans ?_
    rw [hgL]
    exact mul_le_mul_of_nonneg_left hY (by positivity)
  refine ⟨hX.trans (le_add_of_nonneg_right hB0), ?_⟩
  rw [Fintype.sum_sum_type]
  exact add_le_add hX hY

/-- The radii of one field, as used by the site terms. -/
structure Radii (tests : Tests) : Prop where
  valid : tests.Valid
  tau : tests.τ ≤ 1/2
  sigma : tests.σ ≤ tests.τ/200
  delta : Real.sqrt (tests.kpen * tests.δ) ≤ tests.σ/8

/-- A site term is flat unless the coordinate is away from the reference field. -/
theorem far_of_chord {tests : Tests} (h : Radii tests) (χ : PassProfile (1/4) (1/2))
    {v w s : Amb d} (hv : ‖v‖ ≤ 1/16) (hs : ‖s - v‖ ≤ Real.sqrt (tests.kpen * tests.δ)/4)
    (hc : min (tests.kpen * tests.δ) (tests.σ^2/4) ≤ chordFun χ v w) :
    Real.sqrt (tests.kpen * tests.δ)/2 < ‖w - s‖ := by
  have hσ : 0 < tests.σ := h.valid.2.2.2.2.2.2.2.2.2.2.1
  have hkδ : 0 < tests.kpen * tests.δ :=
    mul_pos h.valid.2.1 h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set r := Real.sqrt (tests.kpen * tests.δ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hkδ
  have hr2 : r^2 = tests.kpen * tests.δ := Real.sq_sqrt hkδ.le
  have hr8 := h.delta
  have hsmall : r ≤ 1/1000 := by
    have := h.tau
    have := h.sigma
    linarith
  by_contra hfar
  have h1 : ‖w - v‖ ≤ 3/4 * r := by
    have := norm_sub_le_norm_sub_add_norm_sub w s v
    linarith [not_lt.mp hfar]
  have h2 : ‖w‖ ≤ 1/4 := by
    have := norm_le_norm_sub_add w v
    linarith
  have h3 := (chordFun_le χ (hv.trans (by norm_num)) h2).trans
    (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have h4 : min (tests.kpen * tests.δ) (tests.σ^2/4) = tests.kpen * tests.δ := by
    refine min_eq_left ?_
    rw [← hr2]
    have := pow_le_pow_left₀ hr0.le hr8 2
    nlinarith [sq_nonneg tests.σ]
  rw [h4, ← hr2] at hc
  nlinarith [pow_pos hr0 2]

/-- The exponential moments of all mixed jets through order eight. -/
theorem jet_moment (K : Consts) (d : ℕ) (radial : PassProfile (1/4) (1/2)) {tests : Tests}
    (hR : Radii tests) (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2))
    (wallCut : PassProfile 1 2) (j : ℕ) (Ader : ℕ → ℝ) {Ch ch vh : ℝ} (hCh : 0 < Ch)
    (hch : 0 < ch) (hvh : 0 < vh) (Ct : ℝ) {ct : ℝ} (hct : 0 < ct) (L P : ℕ) (hP : P ≠ 0)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C c₁ : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ ∀ (G : Geo K d), G.g.L = L → ∀ ac : ℝ, 0 < ac →
      G.D.tests = tests → G.D.radial = radial → HEq G.D.penCut penCut →
      G.D.wallCut = wallCut →
      G.g.LocalCentres G.D.tests.τ j G.D.centres →
      G.g.CentreJetBound (4*G.D.tests.τ) (Ader 8) ac G.D.centres 8 →
      G.D.HistoryControl Ch ch vh → 1 ≤ G.D.b →
      (∀ x, ‖G.D.centreCoord G.V G.E x‖ ≤ 1/16) →
      (∀ z, ∃ q : Config G.g.X (d+1), (∀ x, (q x : Amb (d+1)) = G.D.q G.V G.E z x) ∧
        q ∈ chart G.D.tests.τ) →
      ∀ (zs : EuclidCoords G.g.X d), (∀ x, ‖euclidSite zs x‖ ≤ 1) →
      (∀ x, ‖euclidSite zs x - G.D.centreCoord G.V G.E x‖ ≤
        Real.sqrt (G.D.tests.kpen * G.D.tests.δ)/4) →
      ∀ (μ : Measure (EuclidCoords G.g.X d)) [IsProbabilityMeasure μ],
      (∀ x u, 0 ≤ u → μ {z | u < ‖euclidSite (z - zs) x‖} ≤
        ENNReal.ofReal (Ct * Real.exp (-ct * G.D.b * u^2))) →
      ∀ N : ℕ, (∀ x, eLpNorm (fun z => 1 + wallSite G.D.radial G.D.tests G.D.wallCut N
          (fun y => G.D.centreCoord G.V G.E y) x z) ((27*P : ℕ) : ℝ≥0∞) μ ≤
            ENNReal.ofReal (C₁ * (1 + G.D.b))) →
      ∀ m : ℕ, 1 ≤ m → m ≤ 8 →
      ∀ (I : Fin m → G.g.X ⊕ G.g.Y) (v : Fin m → Amb d × Amb (d+1)),
        (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        let f := fun z => conditionalJet
          (fun V' => G.D.J V' (G.D.localFrame G.V G.E V') N) G.V z I v
        AEStronglyMeasurable f μ ∧ eLpNorm f (P : ℝ≥0∞) μ ≤ ENNReal.ofReal
          (C * Real.exp (-c₁ * G.D.b - min vh (K.a/8) * diameter (blockLabel G.g ∘ I))) := by
  have hτ : 0 < tests.τ := hR.valid.2.2.2.2.1
  have hτ1 : tests.τ < 1 := hR.valid.2.2.2.2.2.1
  have hkδ : 0 < tests.kpen * tests.δ :=
    mul_pos hR.valid.2.1 hR.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨CS, hCS, hcentre⟩ := bd_centre K d j (Ader 8)
  obtain ⟨Cch, hCch, n, hchord⟩ := bd_chord K d radial hCS
  obtain ⟨Cq, hCq, hqx⟩ := bd_qx K d hτ
  obtain ⟨CV, hCV, hVh⟩ := bd_Vh K d
  obtain ⟨A, hA, hprof⟩ := profile_jets hR.valid penCut wallCut
  have ha4 : 0 < K.a/4 := by have := K.a_pos; positivity
  obtain ⟨M, hM, hsums⟩ := site_sums (K.a/4) ha4 L
  obtain ⟨M₄, hM₄, hsm⟩ := sum_moment Ct hct (8*n) P hP
  set Cφ := max Cq CV with hCφ
  set κ := min vh (K.a/8) with hκ
  have hκ0 : 0 ≤ κ := le_min hvh.le (by have := K.a_pos; positivity)
  set u := Real.sqrt (tests.kpen * tests.δ)/2 with hu
  have hu0 : 0 < u := by have := Real.sqrt_pos.mpr hkδ; positivity
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP
  set c₁ := min ch (ct * u^2 / (6*P)) with hc₁
  have hc₁0 : 0 < c₁ := lt_min hch (by positivity)
  set C9 : ℝ := (9 / c₁)^9 * Real.exp c₁ with hC9
  have hC90 : 0 ≤ C9 := mul_nonneg (pow_nonneg (div_nonneg (by norm_num) hc₁0.le) _)
    (Real.exp_nonneg _)
  set H := partitionCount * Ch * max 1 (Cφ * M)^8 with hH
  have hH0 : 0 ≤ H := mul_nonneg (mul_nonneg partitionCount_nonneg hCh.le)
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  set Kt := partitionCount * max 1 Cch^8 * 2^(8*n) * A with hKt
  have hKt0 : 0 ≤ Kt := mul_nonneg (mul_nonneg (mul_nonneg partitionCount_nonneg
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)) (by positivity)) hA
  refine ⟨H + Kt * M * M₄ * C₁^9 * C9, c₁, add_nonneg hH0 (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg hKt0 hM) hM₄) (pow_nonneg hC₁ _)) hC90), hc₁0, ?_⟩
  intro G hGL ac hac htests hrad hpc hwc hloc hjet hHist hb hcentres hchart zs hzs hzsc μ _
    htail N hpen m hm hm8 I v hv f
  subst htests hrad hwc
  obtain rfl := eq_of_heq hpc
  -- the points at which the jets are taken
  let Pz : EuclidCoords G.g.X d → Pt K d := fun z =>
    { G with z := z, m := m, I := I, v := v, unit := hv }
  set P0 := Pz 0 with hP0def
  set S := G.D.centres with hS
  set A4 : Set (G.g.Y → Amb (d+1)) := ambientChart (chart (4*G.D.tests.τ)) with hA4
  have hA4o : IsOpen A4 :=
    CompactLocalCentres.isOpen_ambientChart _ (CompactLocalCentres.isOpen_chart _)
  have hV4 : (fun Y => (G.V Y : Amb (d+1))) ∈ A4 := by
    refine ⟨fun Y => ne_zero_of_mem_unit_sphere (G.V Y), ?_⟩
    simp only [CompactLocalCentres.unitSpin_coe]
    intro e
    have h1 : chord G.V e < 2*G.D.tests.τ := G.chartV e
    linarith
  set O : Set (G.g.Y → Amb (d+1)) :=
    interior {w | w ∈ A4 ∧ ∀ x, ‖centre P0 S x (w, P0.z)‖ < 1/2} with hO
  have hOo : IsOpen O := isOpen_interior
  have hOA : O ⊆ A4 := fun w hw => (interior_subset hw).1
  have hbase : ∀ x, centre P0 S x P0.p₀ = G.D.centreCoord G.V G.E x := by
    intro x
    ext k
    rw [centre_apply, P0.Th_base]
    rw [show transport (P0.T0 x) (P0.T0 x) (P0.frameMap x (EuclideanSpace.single k 1)) =
      P0.frameMap x (EuclideanSpace.single k 1) from
      ConditionalFrameTransport.transport_self (P0.tangent_frame x _)]
    rw [show centreSpin P0 S x P0.p₀ = (S G.V x : Amb (d+1)) from
      CompactLocalCentres.normalizedExtension_coe (fun V' => (S V' x : Amb (d+1))) G.V,
      ← P0.E_eq]
    rfl
  have hVO : P0.p₀.1 ∈ O := by
    rw [hO, mem_interior_iff_mem_nhds]
    refine Filter.inter_mem (hA4o.mem_nhds hV4) ?_
    refine eventually_all.mpr fun x => ?_
    have hc := (hcentre P0 S ac hac hloc hjet A4 hA4o hV4 subset_rfl x).smooth
    have h1 : ContinuousAt (centre P0 S x) P0.p₀ :=
      hc.continuousOn.continuousAt ((jets P0 A4 hA4o hV4).isOpen.mem_nhds
        (jets P0 A4 hA4o hV4).mem)
    have h2 : ContinuousAt (fun w : G.g.Y → Amb (d+1) => centre P0 S x (w, P0.z))
        P0.p₀.1 :=
      ContinuousAt.comp (g := centre P0 S x) (f := fun w => (w, P0.z)) h1
        (continuousAt_id.prodMk continuousAt_const)
    refine h2.norm.eventually_lt_const ?_
    change ‖centre P0 S x P0.p₀‖ < 1/2
    rw [hbase]
    exact (hcentres x).trans_lt (by norm_num)
  -- the bounds of the variables
  have hcen : ∀ (z : EuclidCoords G.g.X d) (x : G.g.X),
      (jets (Pz z) O hOo hVO).Bd (G.g.index x) 8 (centre (Pz z) S x) 0 CS 0 :=
    fun z x => hcentre (Pz z) S ac hac hloc hjet O hOo hVO hOA x
  have hch' : ∀ (z : EuclidCoords G.g.X d) (x : G.g.X),
      (jets (Pz z) O hOo hVO).Bd (G.g.index x) 8 (siteChord (Pz z) x) 0
        (Cch * (1 + ‖euclidSite z x‖)^n) 0 := fun z x =>
    hchord (Pz z) O hOo hVO x _ (hcen z x) fun p hp => (interior_subset hp.2).2 x
  have hφ : ∀ (z : EuclidCoords G.g.X d) (c : G.g.X ⊕ G.g.Y),
      (jets (Pz z) O hOo hVO).Bd (blockLabel G.g c) 8 (joint (Pz z) c) 0 Cφ 0 := by
    intro z c
    rcases c with x | Y
    · exact (hqx (Pz z) rfl O hOo hVO x).mono le_rfl le_rfl (le_max_left _ _)
    · exact (hVh (Pz z) O hOo hVO Y).mono le_rfl le_rfl (le_max_right _ _)
  -- the pointwise bound
  set Δ : ℝ := ((diameter (blockLabel G.g ∘ I) : ℕ) : ℝ) with hΔ
  have hΔ0 : 0 ≤ Δ := Nat.cast_nonneg _
  set i₀ : Fin m := ⟨0, hm⟩ with hi₀
  set e : G.g.X → ℝ := fun x =>
    Real.exp (-(K.a/4) * siteDist (G.g.index x) (blockLabel G.g (I i₀))) with he
  set gw : G.g.X → EuclidCoords G.g.X d → ℝ := fun x z =>
    wallSite G.D.radial G.D.tests G.D.wallCut N (fun y => G.D.centreCoord G.V G.E y) x z
    with hgw
  have hgw0 : ∀ x z, 0 ≤ gw x z := fun x z =>
    wallSite_nonneg _ hR.valid _ _ _ _ _
  set H₀ := H * Real.exp (-ch * G.D.b) * Real.exp (-κ * Δ) with hH₀
  set Kd := Kt * Real.exp (-(K.a/8) * Δ) with hKd
  have hKd0 : 0 ≤ Kd := mul_nonneg hKt0 (Real.exp_nonneg _)
  have hpt : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞) (jetFun P0 N) (Pz z).p₀ ∧
      ‖f z‖ ≤ H₀ + ∑ x, (Kd * e x) *
        ({z | u < ‖euclidSite (z - zs) x‖}.indicator (fun _ => (1 : ℝ)) z *
          ((1 + ‖euclidSite (z - zs) x‖)^(8*n) * (1 + gw x z)^9)) := by
    intro z
    obtain ⟨q, hq, hqc⟩ := hchart z
    have hr : (q, G.V) ∈ G.D.HistoryDomain := by
      refine ⟨hqc, fun e' => ?_⟩
      have h1 : chord G.V e' < 2*G.D.tests.τ := G.chartV e'
      linarith
    have hrb : (fun c => (joinState (q, G.V) c : Amb (d+1))) =
        fun c => joint (Pz z) c (Pz z).p₀ := by
      funext c
      rcases c with x | Y
      · change (q x : Amb (d+1)) = (Pz z).qx x (Pz z).p₀
        rw [(Pz z).qx_base, hq]
      · change (G.V Y : Amb (d+1)) = (Pz z).Vh Y (Pz z).p₀
        rw [(Pz z).Vh_base]
    have h := jet_bound (Pz z) hR.valid N hb O hOo hVO (κ := κ) (S := M) (Cφ := Cφ)
      (Cs := Cch) (A := A) (n := n) hCh hHist hκ0 (min_le_left _ _)
      (by have := min_le_right vh (K.a/8); linarith) hM
      (fun y => by
        have h := (hsums G.g hGL G.legal y).2
        rwa [show K.a/2/2 = K.a/4 by ring])
      (hφ z) (hch' z) (q, G.V) hr hrb hA (fun s k hk hk8 => hprof N G.D.b hb s k hk hk8) hm hm8
    have hjf : jetFun (Pz z) N = jetFun P0 N := rfl
    rw [hjf] at h
    refine ⟨h.1, ?_⟩
    have hfz : f z = iteratedFDeriv ℝ m (jetFun P0 N) (Pz z).p₀ (fun i => (Pz z).dir i) := by
      change iteratedFDeriv ℝ m (jetFun P0 N) (Pz z).p₀ _ = _
      congr 1
      funext i
      unfold Pt.dir
      rcases hI : I i with y | Y
      · have hP' : (Pz z).I i = .inl y := hI
        rw [hP']
      · have hP' : (Pz z).I i = .inr Y := hI
        rw [hP']
    rw [hfz]
    refine h.2.trans (add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun x _ => ?_))
    · change partitionCount * (Ch * Real.exp (-ch * G.D.b)) * max 1 (Cφ * M)^8 *
        Real.exp (-κ * Δ) = H₀
      rw [hH₀, hH]
      ring
    set R := (jets (Pz z) O hOo hVO).reach (G.g.index x) (a := m) fun i => i with hRr
    set w : Amb d := euclidSite z x with hw
    set ρ := ‖euclidSite (z - zs) x‖ with hρ
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    change JetData.compConst 8 (siteCoeff (Pz z) N A x) (Cch * (1 + ‖w‖)^n) *
      Real.exp (-(K.a/2) * max 0 R) ≤ _
    have hsc : siteCoeff (Pz z) N A x ≤
        {z | u < ‖euclidSite (z - zs) x‖}.indicator (fun _ => (1 : ℝ)) z *
          (A * (1 + gw x z)^9) := by
      have hchordz : siteChord (Pz z) x (Pz z).p₀ =
          chordFun G.D.radial (G.D.centreCoord G.V G.E x) w := by
        change chordFun G.D.radial (centre P0 S x P0.p₀) w = _
        rw [hbase]
      have hgwz : wallApprox G.D.tests G.D.wallCut N (siteChord (Pz z) x (Pz z).p₀) = gw x z := by
        rw [hchordz]
        change _ = wallApprox G.D.tests G.D.wallCut N
          (radialChord G.D.radial w (G.D.centreCoord G.V G.E x))
        rw [radialChord_eq]
      have hg9 : 0 ≤ A * (1 + gw x z)^9 := mul_nonneg hA (pow_nonneg (by
        linarith [hgw0 x z]) _)
      unfold siteCoeff
      split_ifs with hs
      · exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) hg9
      · have hfar : u < ρ := by
          have h1 := far_of_chord hR G.D.radial (hcentres x) (hzsc x)
            (show min (G.D.tests.kpen * G.D.tests.δ) (G.D.tests.σ^2/4) ≤
              chordFun G.D.radial (G.D.centreCoord G.V G.E x) w by
                rw [← hchordz]
                exact not_lt.mp hs)
          exact h1
        rw [indicator_of_mem (show z ∈ {z | u < ‖euclidSite (z - zs) x‖} from hfar), one_mul]
        change A * (1 + wallApprox G.D.tests G.D.wallCut N
          (siteChord (Pz z) x (Pz z).p₀))^9 ≤ _
        rw [hgwz]
    have hwρ : 1 + ‖w‖ ≤ 2 * (1 + ρ) := by
      have h1 : w = euclidSite (z - zs) x + euclidSite zs x := by
        change siteL x z = siteL x (z - zs) + siteL x zs
        rw [map_sub]
        abel
      have h2 : ‖w‖ ≤ ρ + 1 := by
        rw [h1]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hzs x))
      linarith
    have hcomp : JetData.compConst 8 (siteCoeff (Pz z) N A x) (Cch * (1 + ‖w‖)^n) ≤
        partitionCount * siteCoeff (Pz z) N A x * (max 1 Cch^8 * (2^(8*n) * (1 + ρ)^(8*n))) := by
      have hsc0 : 0 ≤ siteCoeff (Pz z) N A x := by
        unfold siteCoeff
        split_ifs
        · exact le_rfl
        · exact mul_nonneg hA (pow_nonneg (by
            have := wall_nonneg hR.valid G.D.wallCut N (siteChord (Pz z) x (Pz z).p₀)
            change 0 ≤ 1 + wallApprox G.D.tests G.D.wallCut N (siteChord (Pz z) x (Pz z).p₀)
            linarith) _)
      unfold JetData.compConst
      change partitionCount * siteCoeff (Pz z) N A x * max 1 (Cch * (1 + ‖w‖)^n)^8 ≤ _
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg partitionCount_nonneg hsc0)
      have hB : 1 ≤ (2 * (1 + ρ))^n := one_le_pow₀ (by linarith)
      have h1 : max 1 (Cch * (1 + ‖w‖)^n) ≤ max 1 Cch * (2 * (1 + ρ))^n := by
        refine max_le ?_ (mul_le_mul (le_max_right _ _)
          (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) hwρ n)
          (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
          (zero_le_one.trans (le_max_left _ _)))
        exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hB
      refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 8).trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_pow, mul_comm n 8]
    have hreach : Real.exp (-(K.a/2) * max 0 R) ≤ e x * Real.exp (-(K.a/8) * Δ) := by
      rw [he, ← Real.exp_add, Real.exp_le_exp]
      have h1 : (siteDist (G.g.index x) (blockLabel G.g (I i₀)) : ℝ) ≤ R :=
        JetData.le_reach (Q := jets (Pz z) O hOo hVO) (a := m) (fun i => i) i₀
      have hR0 : 0 ≤ R := JetData.reach_nonneg _
      have h2 : Δ ≤ 2 * R := by
        have h3 : ∀ i k : Fin m, (siteDist (blockLabel G.g (I i)) (blockLabel G.g (I k)) : ℝ) ≤
            2 * R := by
          intro i k
          have a1 : (siteDist (G.g.index x) (blockLabel G.g (I i)) : ℝ) ≤ R :=
            JetData.le_reach (Q := jets (Pz z) O hOo hVO) (a := m) (fun i => i) i
          have a2 : (siteDist (G.g.index x) (blockLabel G.g (I k)) : ℝ) ≤ R :=
            JetData.le_reach (Q := jets (Pz z) O hOo hVO) (a := m) (fun i => i) k
          have t := Bg.PathGeometry.dist_triangle (blockLabel G.g (I i)) (G.g.index x)
            (blockLabel G.g (I k))
          rw [Bg.PathGeometry.dist_comm (blockLabel G.g (I i)) (G.g.index x)] at t
          have t' : (siteDist (blockLabel G.g (I i)) (blockLabel G.g (I k)) : ℝ) ≤
              siteDist (G.g.index x) (blockLabel G.g (I i)) +
                siteDist (G.g.index x) (blockLabel G.g (I k)) := by
            exact_mod_cast t
          linarith
        have h4 : diameter (blockLabel G.g ∘ I) ≤ ⌊2 * R⌋₊ := by
          unfold diameter
          exact ciSup_le' fun i => ciSup_le' fun k => Nat.le_floor (h3 i k)
        exact (Nat.cast_le.mpr h4).trans (Nat.floor_le (by linarith))
      rw [max_eq_right hR0]
      have ha := K.a_pos
      have m1 := mul_le_mul_of_nonneg_left h1 ha4.le
      have m2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ K.a/8 by positivity)
      linear_combination m1 + m2
    have hind : 0 ≤ {z | u < ‖euclidSite (z - zs) x‖}.indicator (fun _ => (1 : ℝ)) z :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    have hrest : 0 ≤ max 1 Cch^8 * (2^(8*n) * (1 + ρ)^(8*n)) :=
      mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
        (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
    have hg9 : 0 ≤ A * (1 + gw x z)^9 := mul_nonneg hA (pow_nonneg (by
      linarith [hgw0 x z]) _)
    have h5 := hcomp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsc partitionCount_nonneg) hrest)
    refine (mul_le_mul h5 hreach (Real.exp_nonneg _) (mul_nonneg (mul_nonneg
      partitionCount_nonneg (mul_nonneg hind hg9)) hrest)).trans_eq ?_
    rw [hKd, hKt]
    ring
  -- measurability and the norm
  have hfc : Continuous f := by
    have hfz : f = fun z => iteratedFDeriv ℝ m (jetFun P0 N) (Pz z).p₀ (fun i => P0.dir i) := by
      funext z
      change iteratedFDeriv ℝ m (jetFun P0 N) (Pz z).p₀ _ = _
      congr 1
      funext i
      unfold Pt.dir
      rcases hI : I i with y | Y
      · have hP' : P0.I i = .inl y := hI
        rw [hP']
      · have hP' : P0.I i = .inr Y := hI
        rw [hP']
    rw [hfz]
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have h1 : ContinuousAt (iteratedFDeriv ℝ m (jetFun P0 N)) (Pz z).p₀ :=
      (hpt z).1.continuousAt_iteratedFDeriv (by exact_mod_cast le_top (a := (m : ℕ∞)))
    let q : EuclidCoords G.g.X d → P0.Par := fun z => ((fun Y => (G.V Y : Amb (d+1))), z)
    have h2 : ContinuousAt q z :=
      (continuous_const.prodMk continuous_id : Continuous q).continuousAt
    exact (continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin m => P0.Par) ℝ)
      (fun i => P0.dir i)).continuousAt.comp
      (ContinuousAt.comp (g := iteratedFDeriv ℝ m (jetFun P0 N)) (f := q) h1 h2)
  have hfm : AEStronglyMeasurable f μ := hfc.aestronglyMeasurable
  refine ⟨hfm, ?_⟩
  have hmeas := hsm G.g.X (EuclidCoords G.g.X d) μ (fun x z => ‖euclidSite (z - zs) x‖) gw G.D.b u
    (C₁ * (1 + G.D.b)) H₀ (fun x => Kd * e x) f hb hu0.le
    (mul_nonneg hC₁ (by linarith))
    (mul_nonneg (mul_nonneg hH0 (Real.exp_nonneg _)) (Real.exp_nonneg _))
    (fun x => mul_nonneg hKd0 (Real.exp_nonneg _)) hfm
    (fun x => (continuous_siteRadius zs x).measurable) (fun x z => norm_nonneg _)
    (fun x => (continuous_wallSite _ hR.valid _ _ _ _).measurable) hgw0 htail hpen
    (fun z => (hpt z).2)
  refine hmeas.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum : ∑ x, Kd * e x ≤ Kd * M := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsums G.g hGL G.legal _).1 hKd0
  have hexp : Real.exp (-ct * G.D.b * u^2 / (3*P)) ≤ Real.exp (-c₁ * G.D.b) *
      Real.exp (-c₁ * G.D.b) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : c₁ ≤ ct * u^2 / (6*P) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hb)
    have h3 : -ct * G.D.b * u^2 / (3*P) = -(2 * (ct * u^2 / (6*P) * G.D.b)) := by
      field_simp
      ring
    rw [h3]
    linarith
  have hpow := pow_le_exp hc₁0 (zero_le_one.trans hb) 9 (by norm_num)
  have h9 : (C₁ * (1 + G.D.b))^9 ≤ C₁^9 * (C9 * Real.exp (c₁ * G.D.b)) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left (hpow.trans_eq ?_) (pow_nonneg hC₁ _)
    rw [hC9, Nat.cast_ofNat]
  have hexp1 : Real.exp (-c₁ * G.D.b) * Real.exp (c₁ * G.D.b) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  set E := Real.exp (-c₁ * G.D.b) with hE
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  set D' := Real.exp (-κ * Δ) with hD'
  have hD0 : 0 ≤ D' := Real.exp_nonneg _
  have hΔ8 : Real.exp (-(K.a/8) * Δ) ≤ D' := by
    rw [hD', Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hΔ0
  have hH0E : H₀ ≤ H * E * D' := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hH0) hD0
    rw [hE, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (zero_le_one.trans hb)
  have hsite : (∑ x, Kd * e x) * (M₄ * Real.exp (-ct * G.D.b * u^2 / (3*P)) *
      (C₁ * (1 + G.D.b))^9) ≤ Kt * M * M₄ * C₁^9 * C9 * E * D' := by
    have h1 : M₄ * Real.exp (-ct * G.D.b * u^2 / (3*P)) * (C₁ * (1 + G.D.b))^9 ≤
        M₄ * (E * E) * (C₁^9 * (C9 * Real.exp (c₁ * G.D.b))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp hM₄) h9
        (pow_nonneg (mul_nonneg hC₁ (by linarith)) _)
        (mul_nonneg hM₄ (mul_nonneg hE0 hE0))
    have h2 : M₄ * (E * E) * (C₁^9 * (C9 * Real.exp (c₁ * G.D.b))) =
        M₄ * C₁^9 * C9 * E := by
      linear_combination (M₄ * C₁^9 * C9 * E) * hexp1
    have h3 : Kd * M ≤ Kt * D' * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ8 hKt0) hM
    refine (mul_le_mul (hsum.trans h3) (h1.trans_eq h2) ?_ ?_).trans_eq (by ring)
    · exact mul_nonneg (mul_nonneg hM₄ (Real.exp_nonneg _))
        (pow_nonneg (mul_nonneg hC₁ (by linarith)) _)
    · exact mul_nonneg (mul_nonneg hKt0 hD0) hM
  refine (add_le_add hH0E hsite).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add, ← hE, ← neg_mul, ← hD']
  ring

end SigmaModel.ConditionalWallDerivatives
