module

public import SigmaModel.Statements.Excess.Sides
public import SigmaModel.Statements.Loc.Rectangle
public import SigmaModel.Statements.Main
public import SigmaModel.Statements.Mass.Plane
public import SigmaModel.Statements.Reflection.Edge

/-!
# t.mass.plane and t.mass (L307–L320, L6584–L6634, L7294–L7308)

Assemble the quantitative plane mass and Theorem A from the named estimates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

private theorem shift_iterate {n : ℕ} (t : ℕ) (q : Config (Site 0 0) n) (x : Site 0 0) :
    (shiftOne^[t] q) x = q (x.1 + (t : ZMod 0), x.2) := by
  induction t generalizing q with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, shiftOne]
    congr 1
    ext
    · push_cast; ring
    · rfl

private theorem measurable_shiftOne {n : ℕ} : Measurable (shiftOne : Config (Site 0 0) n → _) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem measurable_reflect {n : ℕ} : Measurable (reflect : Config (Site 0 0) n → _) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem coordInt_neg (a : ZMod 0) : coordInt (-a) = -coordInt a := rfl

private theorem coordInt_add (a : ZMod 0) (t : ℕ) : coordInt (a + (t : ZMod 0)) = coordInt a + t := by
  have h : ∀ x y : ZMod 0, coordInt (x + y) = coordInt x + coordInt y := fun _ _ => rfl
  have h' : coordInt (t : ZMod 0) = (t : ℤ) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.cast_succ, h, ih]; push_cast; rfl
  rw [h, h']


/-- The bounded tests are square-integrable. -/
private theorem massHalfLocal_memLp {n : ℕ} {F : Config (Site 0 0) n → ℝ} (h : IsHalfLocal F)
    (μ : ProbabilityMeasure (Config (Site 0 0) n)) {τ : Config (Site 0 0) n → Config (Site 0 0) n}
    (hτ : Measurable τ) (p : ENNReal) : MemLp (F ∘ τ) p μ.1 := by
  obtain ⟨C, hC⟩ := h.2.1
  have : IsProbabilityMeasure μ.1 := μ.2
  exact MemLp.of_bound (h.1.comp hτ).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun q => by simpa using hC (τ q))

/-- A function of finitely many spins read through a map of sites is supported on the image. -/
private theorem supported_of_dependsOn {n : ℕ} (hn : 3 ≤ n) (μ : Measure (Config (Site 0 0) n))
    {F : Config (Site 0 0) n → ℝ} (hF : Measurable F) {A : Set (Site 0 0)} (hA : DependsOn F A)
    (σ : Site 0 0 → Site 0 0) (S : Set (Site 0 0)) (hS : ∀ x ∈ A, σ x ∈ S) :
    MassSupportedAE μ S (fun q => F fun x => q (σ x)) := by
  classical
  have : Nontrivial (Amb n) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨e⟩ : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine ⟨fun c => F fun x => if h : σ x ∈ S then c ⟨σ x, h⟩ else e, hF.comp ?_, ?_⟩
  · refine Measurable.of_eval fun x => ?_
    by_cases h : σ x ∈ S
    · simpa [h] using measurable_pi_apply _
    · simp [h]
  · refine Filter.Eventually.of_forall fun q => hA fun x hx => ?_
    simp [hS x hx]

/-- The witness as two observables in separated half-planes. -/
theorem massPlaneAngleWitness_slab (h : MassPlaneAngleWitness.Stmt) (h1 : MassAngles.Stmt)
    (h2 : MobNormalizer.Stmt) (h4 : DyadicFullWeakLimit.Stmt)
    (h5 : DyadicPlaneSpatialSymmetry.Stmt) :
    ∀ n : ℕ, ∀ hn : 3 ≤ n, ∃ d η A β₀ : ℝ, 0 < d ∧ 0 < η ∧ η ≤ A ∧ 0 < β₀ ∧
    ∀ β ≥ β₀, ∀ μ : ProbabilityMeasure (Config (Site 0 0) n),
      IsDyadicPlaneLimit (by omega : 0 < n) β μ →
      ∃ F G : Config (Site 0 0) n → ℝ, MemLp F 2 μ.1 ∧ MemLp G 2 μ.1 ∧
        IsOInvariant F ∧ IsOInvariant G ∧
        MassSupportedAE μ.1 {x | coordInt x.1 ≤ 0} F ∧
        MassSupportedAE μ.1 {x | d * rBeta n β ≤ (coordInt x.1 : ℝ)} G ∧
        η ≤ covariance F G μ.1 ∧ Real.sqrt (variance F μ.1 * variance G μ.1) ≤ A := by
  intro n hn
  obtain ⟨d, η, A, b, hd, hη, hηA, hb, h⟩ := h h1 h2 h4 h5 n hn
  refine ⟨d, η, A, b, hd, hη, hηA, hb, fun β hβ μ hμ => ?_⟩
  obtain ⟨t, F, G, _, hdt, hF, hG, hFI, hGI, hcov, hvar⟩ := h β hβ μ hμ
  have hsh : (shiftOne^[t] : Config (Site 0 0) n → _) =
      fun q (x : Site 0 0) => q (x.1 + (t : ZMod 0), x.2) := by
    funext q x; exact shift_iterate t q x
  refine ⟨F ∘ reflect, G ∘ shiftOne^[t], massHalfLocal_memLp hF μ measurable_reflect 2,
    massHalfLocal_memLp hG μ (measurable_shiftOne.iterate t) 2, fun g q => hFI g (reflect q), fun g q => ?_, ?_, ?_,
    hcov, hvar⟩
  · rw [hsh]; exact hGI g _
  · obtain ⟨S, hS, hdep⟩ := hF.2.2
    refine supported_of_dependsOn hn μ.1 hF.1 hdep (fun x => (-x.1, x.2)) _ fun x hx => ?_
    simpa [coordInt_neg] using hS x hx
  · obtain ⟨S, hS, hdep⟩ := hG.2.2
    rw [hsh]
    refine supported_of_dependsOn hn μ.1 hG.1 hdep (fun x => (x.1 + (t : ZMod 0), x.2)) _ fun x hx => ?_
    have h0 : (0 : ℝ) ≤ (coordInt x.1 : ℝ) := by exact_mod_cast hS x hx
    simp only [Set.mem_ofPred_eq, coordInt_add]
    push_cast
    linarith

/-- `PlaneAngularWitness.Stmt` of Reflection is a consequence of `MassPlaneAngleWitness.Stmt`. -/
theorem planeAngularWitness_of_mass (h : MassPlaneAngleWitness.Stmt)
    (h1 : MassAngles.Stmt) (h2 : MobNormalizer.Stmt) (h4 : DyadicFullWeakLimit.Stmt)
    (h5 : DyadicPlaneSpatialSymmetry.Stmt) : PlaneAngularWitness.Stmt := by
  intro n hn
  obtain ⟨d, η, A, b, hd, hη, hηA, hb, h⟩ := h h1 h2 h4 h5 n hn
  refine ⟨b, hb, fun β hβ μ hμ => ?_⟩
  obtain ⟨t, F, G, ht, hdt, hF, hG, hFI, hGI, hcov, hvar⟩ := h β hβ μ hμ
  have : IsProbabilityMeasure μ.1 := μ.2
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hsh : (shiftOne^[s] : Config (Site 0 0) n → _) =
      fun q (x : Site 0 0) => q (x.1 + (s : ZMod 0), x.2) := by
    funext q x; exact shift_iterate s q x
  set c := ∫ q, F q ∂μ.1 with hc
  set c' := ∫ q, G (shiftOne^[s] q) ∂μ.1 with hc'
  have iF : Integrable F μ.1 := by
    simpa using (massHalfLocal_memLp hF μ measurable_id 1).integrable le_rfl
  have iFr : Integrable (F ∘ reflect) μ.1 := (massHalfLocal_memLp hF μ measurable_reflect 1).integrable le_rfl
  have iG (k : ℕ) : Integrable (G ∘ shiftOne^[k]) μ.1 :=
    (massHalfLocal_memLp hG μ (measurable_shiftOne.iterate k) 1).integrable le_rfl
  have hmp : MeasurePreserving (shiftOne : Config (Site 0 0) n → _) μ.1 μ.1 := by
    have := h5 n (by omega) β μ hμ (1, 0) (false, false, false)
    convert this using 2 with q
    funext x
    simp only [shiftOne, sqMap, Bool.false_eq_true, ite_false]
    congr 1
    ext <;> simp [add_comm]
  have hmean : ∫ q, G (shiftOne^[s + 1] q) ∂μ.1 = c' := by
    rw [hc']
    simp only [Function.iterate_succ_apply]
    have hm : AEStronglyMeasurable (fun q => G (shiftOne^[s] q)) (μ.1.map shiftOne) := by
      rw [hmp.map_eq]; exact (iG s).aestronglyMeasurable
    have := integral_map hmp.measurable.aemeasurable hm
    rw [hmp.map_eq] at this
    exact this.symm
  have hprod : Integrable (fun q => F (reflect q) * G (shiftOne^[s + 1] q)) μ.1 :=
    (massHalfLocal_memLp hF μ measurable_reflect 2).integrable_mul
      (massHalfLocal_memLp hG μ (measurable_shiftOne.iterate (s + 1)) 2)
  refine ⟨fun q => F q - c, fun q => G (shiftOne^[s] q) - c', ?_, ?_, fun g q => by
    simp only [hFI g q], fun g q => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hm, ⟨C, hC⟩, S, hS, hdep⟩ := hF
    refine ⟨hm.sub_const _, ⟨C + |c|, fun q => (abs_sub _ _).trans (by linarith [hC q])⟩, S, hS, ?_⟩
    intro q q' hq
    simp only [hdep hq]
  · classical
    obtain ⟨hm, ⟨C, hC⟩, S, hS, hdep⟩ := hG
    refine ⟨(hm.comp (measurable_shiftOne.iterate s)).sub_const _,
      ⟨C + |c'|, fun q => (abs_sub _ _).trans (by linarith [hC (shiftOne^[s] q)])⟩,
      S.image (fun x => (x.1 + (s : ZMod 0), x.2)), ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := hS y hy
      simp only [coordInt_add]
      omega
    · intro q q' hq
      simp only
      congr 1
      refine hdep fun x hx => ?_
      rw [shift_iterate, shift_iterate]
      exact hq _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
  · simp only [hsh]
    exact congrArg (· - c') (hGI g _)
  · rw [integral_sub iF (integrable_const _)]
    simp [hc]
  · change ∫ q, (G (shiftOne^[s] q) - c') ∂μ.1 = 0
    have := integral_sub (iG s) (integrable_const (μ := μ.1) c')
    simp only [Function.comp_apply, integral_const, probReal_univ, one_smul] at this
    exact this.trans (by rw [← hc', sub_self])
  · have hcov' : covariance (F ∘ reflect) (G ∘ shiftOne^[s + 1]) μ.1 =
        reflForm μ.1 (fun q => F q - c) ((fun q => G (shiftOne^[s] q) - c') ∘ shiftOne) := by
      rw [covariance_eq_sub (massHalfLocal_memLp hF μ measurable_reflect 2)
        (massHalfLocal_memLp hG μ (measurable_shiftOne.iterate (s + 1)) 2)]
      unfold reflForm
      have e : (fun q => (F (reflect q) - c) *
          ((fun q => G (shiftOne^[s] q) - c') ∘ shiftOne) q) =
          fun q => F (reflect q) * G (shiftOne^[s + 1] q) - c' * F (reflect q)
            - c * G (shiftOne^[s + 1] q) + c * c' := by
        funext q
        simp only [Function.comp_apply, Function.iterate_succ_apply]
        ring
      rw [e, integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul, hmean]
      · simp only [Pi.mul_apply, Function.comp_apply, hmean, integral_const, probReal_univ, smul_eq_mul]
        ring
      · exact hprod
      · exact iFr.const_mul _
      · exact hprod.sub (iFr.const_mul _)
      · exact (iG (s + 1)).const_mul _
      · exact (hprod.sub (iFr.const_mul _)).sub ((iG (s + 1)).const_mul _)
      · exact integrable_const _
    rw [← hcov']
    exact hη.trans_le hcov

theorem massPlane_assembly (hmasses : PlaneMasses.Stmt) (hlower : MassPlaneLower.Stmt)
    (hslab : MassPlaneSlab.Stmt) (hangle : MassPlaneAngleWitness.Stmt)
    (hdecay : ScreenDecay.Stmt) (hlocal : MassPlaneLocalSlab.Stmt)
    (hspatial : DyadicPlaneSpatialSymmetry.Stmt) (hspin : DyadicPlaneSpinSymmetry.Stmt)
    (hangles : MassAngles.Stmt) (hnormalizer : MobNormalizer.Stmt)
    (hfull : DyadicFullWeakLimit.Stmt) :
    MassPlane.Stmt := by
  have hlower := hlower hdecay
  have hslab := hslab hlocal hspatial hspin
  have hangle := massPlaneAngleWitness_slab hangle hangles hnormalizer hfull hspatial
  intro n hn
  obtain ⟨b₁, hb₁, hmass⟩ := hmasses n hn
  obtain ⟨c, b₂, hc, hb₂, hlower⟩ := hlower n hn
  obtain ⟨d, η, A, b₃, hd, hη, hηA, hb₃, hwit⟩ := hangle n hn
  let C := (1 + Real.log (A / η)) / d
  have hA : 0 < A := hη.trans_le hηA
  have hlog : 0 ≤ Real.log (A / η) := Real.log_nonneg ((le_div_iff₀ hη).2 (by simpa using hηA))
  refine ⟨c, C, max b₁ (max b₂ b₃), hc, div_pos (by linarith) hd,
    hb₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ μ hμ
  have hβ₁ : b₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : b₂ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ₃ : b₃ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hβpos := hb₁.trans_le hβ₁
  have hr : 0 < rBeta n β := Real.exp_pos _
  obtain ⟨m, mi, hsp, hall, hinv, horder⟩ := hmass β hβ₁ μ hμ
  have hm := hlower β hβ₂ μ hμ m hsp
  have hmpos := (div_pos hc hr).trans_le hm
  have hI := hslab n hn β hβpos μ hμ true mi (hmpos.le.trans horder) (by simpa using hinv)
  have hU := hslab n hn β hβpos μ hμ false m hmpos.le (by simpa using hall)
  have hAll : MassSlabBound μ.1 (fun _ => True) m := by
    simpa only [Bool.false_eq_true, false_implies] using hU
  have hInv : MassSlabBound μ.1 (MassInvariantAE μ.1) mi := by simpa using hI
  obtain ⟨F, G, hF, hG, hFI, hGI, hFS, hGS, hcov, hvar⟩ := hwit β hβ₃ μ hμ
  have hFI' : MassInvariantAE μ.1 F := fun g => Filter.Eventually.of_forall (hFI g)
  have hGI' : MassInvariantAE μ.1 G := fun g => Filter.Eventually.of_forall (hGI g)
  have hbound := hInv (d * rBeta n β) (mul_nonneg hd.le hr.le) F G hF hG hFI' hGI' hFS hGS
  have hExp := hcov.trans ((le_abs_self _).trans
    (hbound.trans (mul_le_mul_of_nonneg_left hvar (Real.exp_nonneg _))))
  have hpos : 0 < Real.exp (-(d * rBeta n β * mi)) * A := mul_pos (Real.exp_pos _) hA
  have hlog' := Real.strictMonoOn_log.monotoneOn (show η ∈ Set.Ioi 0 from hη)
    (show Real.exp (-(d * rBeta n β * mi)) * A ∈ Set.Ioi 0 from hpos) hExp
  rw [Real.log_mul (Real.exp_ne_zero _) hA.ne', Real.log_exp] at hlog'
  have hup : mi ≤ C / rBeta n β := by
    apply (le_div_iff₀ hr).2
    dsimp [C]
    apply (le_div_iff₀ hd).2
    rw [Real.log_div hA.ne' hη.ne']
    nlinarith
  exact ⟨m, mi, hsp, hall, hinv, hm, horder, hup, hAll, hInv⟩

/-- L7307. The same pressure is used in the trace estimate and in Theorem A.
The local rate comes from the Section 16 all-period comparison. -/
theorem theoremA_assembly (hplane : MassPlane.Stmt) (htrace : CountTrace.Stmt)
    (hsides : CountSides.Stmt) (hpressure : LocPressureExists.Stmt)
    (hrows : CountSpectra.Stmt) (hreal : CountRealTime.Stmt)
    (hrect : LocRectanglePressure.Stmt) (hdyadic : PlaneLimitAlongDyadic.Stmt) :
    TheoremA.Stmt := by
  intro n hn
  obtain ⟨D⟩ := hrows n hn
  obtain ⟨c₁, C₁, b₁, hc₁, hC₁, hb₁, hmasses⟩ := hplane n hn
  obtain ⟨C₂, c₂, b₂, hC₂, hc₂, hb₂, htrace⟩ := htrace n hn
  obtain ⟨C₃, c₃, b₃, hC₃, hc₃, hb₃, hsides⟩ := hsides n hn
  let c := min c₁ (min c₂ c₃)
  let C := max C₁ (max C₂ C₃)
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
  have hC := hC₁.trans_le (le_max_left C₁ (max C₂ C₃))
  refine ⟨c, C, max b₁ (max b₂ b₃), hc, hC, hb₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ
  have hβ₁ : b₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : b₂ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ₃ : b₃ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hβpos := hb₁.trans_le hβ₁
  have hr : 0 < rBeta n β := Real.exp_pos _
  obtain ⟨p, hp⟩ := hpressure n hn β hβpos
  obtain ⟨μ, hμ, htv⟩ := hsides β hβ₃
  have hd := hdyadic n (by omega) β μ hμ
  obtain ⟨m, mi, hsp, hall, hinv, hlow, horder, hupp, _, _⟩ := hmasses β hβ₁ μ hd
  refine ⟨μ.1, p, m, mi, m, μ.2, hμ, hp, hall, hinv, hsp,
    (div_le_div_of_nonneg_right (min_le_left _ _) hr.le).trans hlow, rfl, horder,
    hupp.trans (div_le_div_of_nonneg_right (le_max_left _ _) hr.le), ?_⟩
  intro R _ hR hRC
  have hC₂C : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃C : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc₂c : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃c : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  have error_mono (a b : ℝ) (ha : 0 ≤ a) (haC : a ≤ C) (hbc : c ≤ b) :
      a * Real.exp (-(b * R / rBeta n β)) ≤ C * Real.exp (-(c * R / rBeta n β)) := by
    apply mul_le_mul haC _ (Real.exp_nonneg _) (ha.trans haC)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg R)) hr.le)
  have ht := htrace β p hβ₂ hp D R hR
    ((mul_le_mul_of_nonneg_right hC₂C hr.le).trans hRC)
  have ht' := hreal n hn β p hβpos hp R hR (D β hβpos R hR)
  have hj : 2 ≤ ((((R + 1) / 2 : ℕ) : ℝ)) := by exact_mod_cast (show 2 ≤ (R + 1) / 2 by omega)
  have hexc : 0 ≤ D.s β ((((R + 1) / 2 : ℕ) : ℝ)) R := by
    simpa [CountFamily.s, CountFamily.eval, hβpos, hR] using (ht'.2.1 _ hj).2.1
  refine ⟨(hrect n hn β p hβpos hp R R hR hR).1,
    (le_add_of_nonneg_right hexc).trans (ht.2.trans (error_mono C₂ c₂ hC₂.le hC₂C hc₂c)), ?_⟩
  intro a s hs S hS
  exact (htv R hR ((mul_le_mul_of_nonneg_right hC₃C hr.le).trans hRC) a s hs S hS).trans
    (error_mono C₃ c₃ hC₃.le hC₃C hc₃c)

/-- L6373–L6379. The short-box length fits the requested resolvent range.
Increase the angle exponent so that translating the test loses at most half of
the diagonal lower bound. -/
theorem massAngles_assembly (hdirections : MassLocalDirection.Stmt)
    (hcost : MassLocalCost.Stmt) (hmoments : MassAngleMoments.Stmt)
    (htrial : MassAngleTrial.Stmt) (hdiag : MassAnglePairingLower.Stmt)
    (hpair : FormCalc.MassPairing.Stmt) (hcompare : MassAnglePairingCompare.Stmt) :
    MassAngles.Stmt := by
  have hdiag := hdiag hpair
  intro n hn ρ hρ
  obtain ⟨L₁, hL₁, hdir⟩ := hdirections n hn ρ hρ
  obtain ⟨L₂, hL₂, hcost⟩ := hcost n hn
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy
  have hL₁' := (le_max_left L₁ L₂).trans hL
  have hL₂' := (le_max_right L₁ L₂).trans hL
  have hL' := hL₁.trans hL₁'
  obtain ⟨H₁, hH₁, hdir⟩ := hdir L hL₁' hdy
  obtain ⟨H₂, _, hcost⟩ := hcost L hL₂' hdy
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH
  have hH₁' := (le_max_left H₁ H₂).trans hH
  have hH₂' := (le_max_right H₁ H₂).trans hH
  have hH' := hH₁.trans hH₁'
  obtain ⟨smoothing, hsm, hdir⟩ := hdir H hH₁'
  refine ⟨smoothing, hsm, ?_⟩
  intro mStar hm a C₀ ha hC₀
  have hd := hdir mStar hm a C₀ ha hC₀
  have hcost' := hcost H hH₂' mStar hm a C₀ ha hC₀
  obtain ⟨C, hC, hnorms⟩ := hmoments n L hn hL' hdy H mStar ρ smoothing a C₀ hH' hm ha hC₀ hd
  obtain ⟨η, δ, h₀, hη, _, _, hh₀, htr⟩ :=
    htrial n L hn hL' hdy H mStar ρ smoothing a C₀ hH' hm ha hC₀ hd hcost'
  let T := C ^ 2 / (η ^ 2 / 4)
  obtain ⟨hs, hhs⟩ := exists_nat_ge (T ^ 2)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨C, η ^ 2 / 4, max h₀ hs, hC, by positivity, hh₀.trans (le_max_left _ _), ?_⟩
  intro h hh
  have hh₁ : 1 ≤ h := hh₀.trans ((le_max_left _ _).trans hh)
  have hTh : T ≤ Real.sqrt h := by
    have hrs : (hs : ℝ) ≤ h := by exact_mod_cast ((le_max_right h₀ hs).trans hh)
    rw [← Real.sqrt_sq hT]
    exact Real.sqrt_le_sqrt (hhs.trans hrs)
  obtain ⟨B₁, hB₁, hnorm⟩ := hnorms h hh₁
  obtain ⟨B₂, hB₂, htrial⟩ := htr h ((le_max_left _ _).trans hh)
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), ?_⟩
  intro β B j R _ hgrid hb hR o
  have hβ : 0 < β := (by norm_num : (0 : ℝ) < 2).trans_le (hH'.trans hgrid.1)
  obtain ⟨hlen, htrial'⟩ := htrial β B j R hgrid ((le_max_right _ _).trans hb) hR
  let F := massAngleFunction (n := n) (L := L) ρ smoothing β B j h o
  let G := massAngleFunction (n := n) (L := L) ρ smoothing β B j h
    (o + massAngleAcross (L ^ j))
  have hnorm' := hnorm β B j R hgrid ((le_max_left _ _).trans hb) hR o
  refine ⟨hnorm', ?_⟩
  intro z hz hzmax
  let μ := torusLaw β R R n
  let f := FormCalc.funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))
  let g := FormCalc.funCls (𝕜 := ℂ) μ (fun q => (G (ambient q) : ℂ))
  let M : ℕ := L ^ ⌊δ * (h : ℝ)⌋₊ * L ^ j
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hhpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hβpos : 0 ≤ β := hβ.le
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hscale : z * ((M : ℝ) * Real.sqrt (h / β)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hhpos.le hβpos)]
    have hsq := pow_le_pow_left₀ (mul_nonneg hM (Real.sqrt_nonneg h)) hlen 2
    rw [mul_pow, Real.sq_sqrt hhpos.le, mul_pow, ← pow_mul] at hsq
    rw [mul_comm h 2] at hsq
    have hden : 0 < (L : ℝ) ^ (2 * h) * ((L : ℝ) ^ j) ^ 2 := by positivity
    have hp := (le_div_iff₀ hden).1 hzmax
    have hprod := (mul_le_mul_of_nonneg_left hsq hz).trans hp
    calc
      z * ((M : ℝ) ^ 2 * (h / β)) = (z * ((M : ℝ) ^ 2 * h)) / β := by ring
      _ ≤ β / β := div_le_div_of_nonneg_right hprod hβ.le
      _ = 1 := div_self hβ.ne'
  rcases hnorm' with ⟨hf, _, _, _, _, _, _, _, hfn, _, _, hdiff⟩
  have hlo := hdiag n hn β R hβ hR.1 F hf η (M * Real.sqrt (h / β)) hη
    (mul_nonneg hM (Real.sqrt_nonneg _)) (htrial' o) z hz hscale
  have hdiff' := hcompare n hn β R hβ hR.1 z hz g f
  have hroot : 0 < Real.sqrt h := Real.sqrt_pos.2 hhpos
  have hsmall : (C / Real.sqrt h) * C ≤ η ^ 2 / 4 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < η ^ 2 / 4)).1 hTh
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hroot).2
    nlinarith
  have hmul : ‖g - f‖ * ‖f‖ ≤ η ^ 2 / 4 :=
    (mul_le_mul hdiff hfn (norm_nonneg _) (div_nonneg hC.le hroot.le)).trans hsmall
  change η ^ 2 / 4 ≤ (FormCalc.massPairing μ z g f).re
  change η ^ 2 / 2 ≤ (FormCalc.massPairing μ z f f).re at hlo
  linarith

end SigmaModel

