module

public import SigmaModel.Proofs.Stiff.Inverse.AssemblyInputs
public import SigmaModel.Proofs.Stiff.Inverse.GeometryAssembly
public import SigmaModel.Proofs.Stiff.Inverse.Centre
public import SigmaModel.Proofs.Stiff.Convexity.Proof
public import SigmaModel.Proofs.Stiff.RegularFamily.Main
public import SigmaModel.Proofs.Stiff.WallDerivatives.Proof

/-!
# ConditionalInverse
P2:L2500–2518, with the convexity and concentration of P2:L2520–2564 and
the common-noise comparison of P2:L2566–2586.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory RegularWallFreeEnergy
open scoped NNReal ENNReal

noncomputable section

private theorem site_moment_from_tail {p : ℝ≥0} (hp : 1 ≤ p) {CL cL : ℝ}
    (hCL : 0 ≤ CL) (hcL : 0 < cL) :
    ∃ C > 0, ∀ {g : Grid} {d : ℕ} (μ : Measure (EuclidCoords g.X d))
      [IsProbabilityMeasure μ] (zstar : EuclidCoords g.X d) {τ b : ℝ},
      0 < τ → τ ≤ 1 → (τ^2)⁻¹ ≤ b → ∀ x : g.X, ‖euclidSite zstar x‖ ≤ τ →
      (∀ u : ℝ, 0 ≤ u → μ {z | u < ‖euclidSite (z-zstar) x‖} ≤
        ENNReal.ofReal (CL * Real.exp (-cL*b*u^2))) →
      MemLp (fun z => euclidSite z x) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => euclidSite z x) ≤ C := by
  obtain ⟨C, hC, hh⟩ := RegularSizeEstimate.coordinate_moment_of_minimum hCL hcL hp
  refine ⟨C, hC, ?_⟩
  intro g d μ _ zstar τ b hτ hτ₁ hb x hstar htail
  obtain ⟨hm, hle⟩ := hh μ zstar hτ hb x hstar htail
  have hmeas := (EuclidPair.site_continuous x).aestronglyMeasurable (μ := μ)
  have hs : MemLp (fun z => euclidSite z x) (p : ℝ≥0∞) μ :=
    hm.of_le hmeas (Filter.Eventually.of_forall fun z => by rw [norm_norm])
  refine ⟨hs, ?_⟩
  have hnorm := lpNorm_norm hs.aestronglyMeasurable (p : ℝ≥0∞)
  exact hnorm.ge.trans (hle.trans (mul_le_of_le_one_right hC.le hτ₁))

end

end SigmaModel.ConditionalInverse

namespace SigmaModel

open Compact Stiff MeasureTheory RegularWallFreeEnergy ConditionalInverse
open scoped NNReal ENNReal

theorem ConditionalInverse.proof : ConditionalInverse.Stmt := by
  classical
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨c₀, B₀, hc₀, hB₀, hconv⟩ :=
    ConditionalConvexity.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨cf, hcf, hfam⟩ :=
    RegularFamily.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rd, hrd, hreg⟩ := RegularPotentialJets.proof d hd c B a hc hB ha trunc
  obtain ⟨rt, hrt, htay⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  let rw₀ := min c₀ (min a vh) / 16
  let s := min rd rw₀
  let q := euclidRate c₀ c₀ B₀
  let r := min (a/2) (min c₀ (min (q/2) (s/4)))
  let Cstar := max B₀ (2/c₀)
  have hs : 0 < s := by dsimp only [s, rw₀]; positivity
  have hq : 0 < q := by unfold q euclidRate; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hra : r ≤ a/2 := min_le_left _ _
  have hrc : r ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hrq : r ≤ q/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrs : r ≤ s/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrq' : r < q := hrq.trans_lt (by linarith)
  have hqroot : q ≤ Real.sqrt (c₀/(2*(B₀+1))) := min_le_right _ _
  have hrroot : r ≤ Real.sqrt (c₀/(2*(B₀+1))) := hrq'.le.trans hqroot
  have hcstar : 0 < Cstar := hB₀.trans_le (le_max_left _ _)
  refine ⟨r, Cstar, hr, by linarith, hcstar, fun csp hcsp => ?_⟩
  obtain ⟨Li, hLi, hi⟩ := hconv csp hcsp
  obtain ⟨Lf, _, hf⟩ := hfam csp hcsp
  obtain ⟨Ld, _, hdv⟩ := hreg csp hcsp
  obtain ⟨Lt, _, ht⟩ := htay csp hcsp
  obtain ⟨Lw, _, hw⟩ := ConditionalWallDerivatives.proof d hd trunc radial c B a csp vh
    hc hB ha hcsp hvh
  let L₀ := max Li (max Lf (max Ld (max Lt Lw)))
  refine ⟨L₀, hLi.trans (le_max_left _ _), ?_⟩
  intro L hL hLc M M' p Cc ac hM hM' hp hCc hac
  simp only [L₀, max_le_iff] at hL
  have hLpos : 0 < L := lt_of_lt_of_le (by decide : 0 < 10) (hLi.trans hL.1)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  obtain ⟨τi, σi, CL, cL, hτi, hτi₁, hσi, hσi₁, hCL, hcL, hi⟩ :=
    hi L hL.1 hLc M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨τf, σf, hτf, _, hσf, _, hf⟩ :=
    hf L hL.2.1 hLc (fun _ => M) (fun _ => hM) M' p Cc ac hM' hp hCc hac
  obtain ⟨A, τd, hA, hτd, _, hdv⟩ := hdv L hL.2.2.1 hLc (fun _ => M) (fun _ => hM)
  obtain ⟨At, τt, hAt, hτt, _, ht⟩ := ht L hL.2.2.2.1 hLc M M' hM hM'
  obtain ⟨τw, σw, hτw, _, hσw, _, hw⟩ :=
    hw L hL.2.2.2.2 hLc (fun _ => M) M' p Cc ac hM' hp hCc hac
  let τ₀ := min τi (min τf (min τd (min τt τw)))
  let σ₀ := min σi (min σf σw)
  have hτ₀i : τ₀ ≤ τi := min_le_left _ _
  have hτ₀f : τ₀ ≤ τf := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₀d : τ₀ ≤ τd := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₀t : τ₀ ≤ τt := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ₀w : τ₀ ≤ τw := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hσ₀i : σ₀ ≤ σi := min_le_left _ _
  have hσ₀f : σ₀ ≤ σf := (min_le_right _ _).trans (min_le_left _ _)
  have hσ₀w : σ₀ ≤ σw := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ₀, σ₀, CL, cL, by dsimp [τ₀]; positivity, hτ₀i.trans_lt hτi₁,
    by dsimp [σ₀]; positivity, hσ₀i.trans_lt hσi₁, hCL, hcL, ?_⟩
  intro tests htests hrad pen wall j Ader Ch ch CE hCh hch hCE
  have hτ := hrad.1
  have hτ₁ := hrad.2.1.trans_lt (hτ₀i.trans_lt hτi₁)
  obtain ⟨bi, hbi, Ni, hNi, hi⟩ :=
    hi tests htests (radii_weaken hrad hτ₀i hσ₀i) pen wall j Ader Ch ch hCh hch
  obtain ⟨bf, hbf, Nf, _, hf⟩ :=
    hf tests htests (radii_weaken hrad hτ₀f hσ₀f) pen wall j Ader Ch ch hCh hch
  have hγi : 0 < c₀/(L : ℝ)^2 := by positivity
  choose Aw cw hAw hcw hw' using fun p : ℝ≥0 =>
    hw tests htests (radii_weaken hrad hτ₀w hσ₀w) pen wall j Ader Ch ch hCh hch
      (c₀/(L : ℝ)^2) B₀ c₀ CL cL hγi hB₀ hc₀ hCL hcL (max p 2) (le_max_right _ _)
  choose Q hQ hwgt using fun p : ℝ≥0 =>
    weightMoments_of_tail (p := max p 2) ((by norm_num : (1 : ℝ≥0) ≤ 2).trans (le_max_right _ _))
      hs hcL hCL.le L
  choose Z hZ hsite using fun p : ℝ≥0 =>
    site_moment_from_tail (p := max p 2) ((by norm_num : (1 : ℝ≥0) ≤ 2).trans (le_max_right _ _))
      hCL.le hcL
  obtain ⟨K, hK₀, hK₁, hK₂, hK₃⟩ := height_charts trunc (d := d) tests.τ hτ hτ₁
  let R := A * max 1 (tests.τ^8)⁻¹
  let S := ((L+1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum (s/2)
  let T := ((L+1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum (s/2-r)
  let S₀ := (2/(c₀/(L : ℝ)^2)) * DriftHighPrediction.latticeExpSum (q/L)
  let S₁ := fieldKernelMass L c₀ B₀ r
  let G := max 1 K * ((8/3)*B + CE).toNNReal
  have hS : 0 ≤ S :=
    mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos (by positivity)).le
  have hT : 0 ≤ T :=
    mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos (by linarith)).le
  have hS₀ : 0 < S₀ :=
    mul_pos (by positivity) (DriftHighPrediction.latticeExpSum_pos (by positivity))
  have hS₁ : 0 ≤ S₁ := by
    dsimp only [S₁, fieldKernelMass]
    exact mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos (sub_pos.mpr hrq')).le)
  let C : MomentConstants :=
    ⟨d, R, S, T, S₀, CE, Q, Z, Aw, cw, by dsimp [R]; positivity, hS, hT, hS₀, hCE.le,
      fun p => (hQ p).le, fun p => (hZ p).le, fun p => (hAw p).le, hcw⟩
  refine ⟨max bi bf, hbi.trans (le_max_left _ _), max Ni Nf, hNi.trans (le_max_left _ _),
    C.couplingPrefactor S₁ (2*K) G, fun p => min (C.decay p) (C.decay (2*p)),
    fun p => ⟨C.couplingPrefactor_pos hS₁ _ _ p, lt_min (C.decay_pos p) (C.decay_pos (2*p))⟩, ?_⟩
  intro g hg D hφD htD htrD hrD hwD hpD hb hinput V hV
  have hbiD := (le_max_left bi bf).trans hb
  have hbfD := (le_max_right bi bf).trans hb
  have hbD : 0 < D.b := zero_lt_one.trans_le (hbi.trans hbiD)
  obtain ⟨hpred, hexframe, hi⟩ := hi g hg D hφD htD htrD hrD hwD hpD hbiD hinput V hV
  refine ⟨hpred, hexframe, fun E hE => ?_⟩
  obtain ⟨zstar, hmin, huniq, hz, hstates⟩ := hi E hE
  refine ⟨zstar, hmin, huniq, hz, ?_, ?_⟩
  · intro n hn
    have hn' : ∀ m, n = some m → Ni ≤ m := fun m hm => (le_max_left Ni Nf).trans (hn _ hm)
    obtain ⟨hP, hR, hint, hpart, hprob, htail⟩ := hstates n hn'
    let Wn := match n with | none => D.W V E | some m => D.WM V E m
    have hP' : EuclidPotential Wn (c₀/(g.L : ℝ)^2) := by
      rw [show c₀/(g.L : ℝ)^2 = c₀/(L : ℝ)^2 by rw [hg]]
      cases n <;> exact hP
    have hPg : EuclidPotential Wn (r/(L : ℝ)^2) :=
      potential_mass_mono (by positivity) (div_le_div_of_nonneg_right hrc (sq_nonneg _)) hP
    have hR' := range_mono hrc (show B₀ ≤ Cstar from le_max_left _ _) hR
    have hInv := inverse_graph (hg ▸ hLpos) hc₀ hB₀.le hbD hrc
      hrroot (show 2/c₀ ≤ Cstar from le_max_right _ _) hP' hR hprob
    exact ⟨hPg, hR', hint, hpart, hprob, htail, hInv⟩
  · intro m hm
    have hinput' := hinput
    obtain ⟨hgD, hbump, htestD, hprec, hquad, hstep, hτb, hcentres, hhist⟩ := hinput'
    have hτD : 0 < D.tests.τ := by simpa only [htD] using hτ
    have hτD₁ : D.tests.τ < 1 := by simpa only [htD] using hτ₁
    have hVD : V ∈ chart (2*D.tests.τ) := by simpa only [htD] using hV
    have hpredD : ∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖ := by
      simpa only [hφD] using hpred
    have hV₄ : V ∈ chart (4*D.tests.τ) := fun e => (hVD e).trans (by linarith only [hτD])
    have hV₈ : V ∈ chart (8*D.tests.τ) := fun e => (hVD e).trans (by linarith only [hτD])
    have hNm : Ni ≤ m := (le_max_left _ _).trans hm
    obtain ⟨hP₀, hR₀, _, _, hprob₀, htail₀⟩ := hstates none (by simp)
    obtain ⟨hP₁, hR₁, _, _, hprob₁, htail₁⟩ :=
      hstates (some m) (fun k hk => Option.some.inj hk ▸ hNm)
    have hFam := hf g hg D hφD htD htrD hrD hpD hwD hbfD hinput V hV E hE
    obtain ⟨U₀, hU₀, hF₀⟩ := (hFam none (by simp)).1
    obtain ⟨U₁, hU₁, hF₁⟩ :=
      (hFam (some m) (fun k hk => Option.some.inj hk ▸ (le_max_right Ni Nf).trans hm)).1
    let F : Families D V E m (cf/(L : ℝ)^2) :=
      ⟨fun | none => U₀ | some _ => U₁, fun | none => hU₀ | some _ => hU₁, hF₀, hF₁⟩
    obtain ⟨Sstar, hS⟩ := hcentres
    have hzD (x : g.X) : ‖euclidSite zstar x‖ < D.tests.τ/64 := by simpa only [htD] using (hz x).2
    have hclose := centre_near_minimum hE hτD huniq
      (fun x => (hzD x).le.trans (by linarith only [hτD])) (hS.1 V hV₈)
      (fun x => (hS.2.2.2.2 V hV₄ x).1)
    have hcent (x : g.X) : ‖D.centreCoord V E x‖ < 1 := by
      have hh := norm_le_norm_sub_add (D.centreCoord V E x) (euclidSite zstar x)
      rw [norm_sub_rev] at hh
      have hδ := hrad.2.2.2.2.2
      have hσ := hrad.2.2.2.1
      have hs' : tests.σ ≤ 1/100 := by
        have hσ' := mul_le_mul_of_nonneg_right (hσ₀i.trans hσi₁.le) hτ.le
        exact hσ.trans (hσ'.trans (mul_le_of_le_one_right (by norm_num) hτ₁.le))
      have hδ' := hclose x
      rw [htD] at hδ'
      linarith only [hh, hδ, hs', hδ', (hz x).2, hτ₁]
    have htd : D.tests.τ ≤ τd := by simpa only [htD] using hrad.2.1.trans hτ₀d
    have htt : D.tests.τ ≤ τt := by simpa only [htD] using hrad.2.1.trans hτ₀t
    obtain ⟨hu, hin, _⟩ := ht g hg hgD D hbump htrD hτD htt hτb hprec hquad p hstep V hVD E hE
    have hField : ConditionalInterpolation.FieldData D V E := ⟨hE, hτD, hτD₁, hstep.1, hu, hin⟩
    have hvar := field_gauge_expansion hr.le (hra.trans (by linarith only [ha]))
      hCE.le hbD htestD hE hField hprec.2.2.2.2.2 hpredD hhist hS.2.1 hV₄ hcent
    have hregD := hdv g hg hgD D hbump htrD hτD htd hτb hprec hquad M' p hM' hstep V hVD E hE
    have hjets : AllRegularJets D V E C.A s := by
      simpa only [C, R, htD] using regular_allJet_bound hA.le (min_le_left rd _) hτD hτD₁.le hregD
    have htDτb : (tests.τ^2)⁻¹ ≤ D.b := by simpa only [htD] using hτb
    have hz' (x : g.X) : ‖euclidSite zstar x‖ ≤ tests.τ := (hz x).2.le.trans (by linarith only [hτ])
    have hwalljet (p : ℝ≥0) (hp : 2 ≤ p) :
        WallJetBounds D V E m p (C.wall p) (C.rate p) s := by
      have hh := hw' p g hg D htD htrD hrD hpD hwD hinput V hV E hE m hP₁ hR₁ zstar hmin
        (fun x => by
          have hh := hclose x
          rw [htD] at hh
          linarith only [hh, Real.sqrt_nonneg (tests.kpen*tests.δ)]) htail₁
      apply wall_table_weaken (r := rw₀) (hAw p).le (min_le_right _ _)
      intro k hk hk₈ I v hv
      simpa only [C, rw₀, div_mul_eq_mul_div, max_eq_left hp] using hh.2 k hk hk₈ I v hv
    have hWeight (p : ℝ≥0) (hp : 2 ≤ p) (μ : Measure (EuclidCoords g.X d))
        (hprob : IsProbabilityMeasure μ)
        (htail : ∀ x u, 0 ≤ u → μ {z | u < ‖euclidSite (z-zstar) x‖} ≤
          ENNReal.ofReal (CL * Real.exp (-cL*D.b*u^2))) : WeightMoments μ p s (C.Q p) := by
      let _ := hprob
      simpa only [C, max_eq_left hp] using hwgt p hgD hg μ zstar hτ hτ₁.le htDτb hz' htail
    have hCoord (p : ℝ≥0) (hp : 2 ≤ p) (μ : Measure (EuclidCoords g.X d))
        (hprob : IsProbabilityMeasure μ)
        (htail : ∀ x u, 0 ≤ u → μ {z | u < ‖euclidSite (z-zstar) x‖} ≤
          ENNReal.ofReal (CL * Real.exp (-cL*D.b*u^2))) (x : g.X) :
        MemLp (fun z => euclidSite z x) (p : ℝ≥0∞) μ ∧
          euclidLp μ p (fun z => euclidSite z x) ≤ C.Z p := by
      let _ := hprob
      simpa only [C, max_eq_left hp] using hsite p μ zstar hτ hτ₁.le htDτb x (hz' x) (htail x)
    have hTable : FieldTables D V E m C s :=
      ⟨hjets, hwalljet, fun p hp => hWeight p hp _ hprob₀ htail₀,
        fun p hp => hWeight p hp _ hprob₁ htail₁, fun p hp x => hCoord p hp _ hprob₀ htail₀ x,
        fun p hp x => hCoord p hp _ hprob₁ htail₁ x⟩
    have hread := conditional_readout D V E hr.le (hra.trans (by linarith only [ha])) hB.le hCE.le
      hprec.2.2.2.2.2 hpredD hE hτD hτD₁ (K := K)
      (by simpa only [htrD, htD] using hK₀) (by simpa only [htrD, htD] using hK₁)
      (by simpa only [htrD, htD] using hK₂) (by simpa only [htrD, htD] using hK₃)
    have hrs'' : r < s/2 := by linarith only [hs, hrs]
    exact coupling_from_range F rfl hgD hg hc₀ hB₀.le hr.le hrs'' hrq' rfl rfl rfl hS₁
      hTable hE hbD hP₀ hP₁ hR₀ hR₁ hvar (2*K) G hread

end SigmaModel
