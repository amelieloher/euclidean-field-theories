module

public import SigmaModel.Statements.Tilt.Recovery
public import SigmaModel.Statements.Tilt.Moments
public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Proofs.Tilt.InitialCoupling.Lift
public import SigmaModel.Proofs.Tilt.InitialCoupling.Offsets
public import SigmaModel.Proofs.Tilt.InitialCoupling.Estimates

/-!
# `TiltInitialCoupling`: initial and averaged microscopic discrepancies (P2:L5615–5633)

The theorem takes three statements which have no closed proof yet: `TiltMomentTransport`
(P2:L5294–5298), `CalScalarApprox` (P2:L4980–4983) and `CalScalarBump` (P2:L4988–4991).

At a fixed depth `k` the profile of the averages `X^k` is coupled at all offsets which a block
average after `m_k` steps can read; this finite set does not depend on the schedule. The coupling
is lifted to the runs (P2:L5624). The level field `v^k` is compared with its own `U^k` in each
run, and the two `U^k` by the profile coupling. In the averaged bound the common deterministic
calibration `λ` cancels.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt
open scoped ENNReal NNReal

namespace SigmaModel.TiltInitialCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules} {E : Reference D true}

/-- The reference law is the restart of its own end field. -/
private theorem fromEnd_reference (hE : E.Valid r) :
    E.fromEnd (E.P.map (Run.v (Fin.last s.J))) = E.P := by
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have := hE.2.2.2.1.2.2.2.2.2.2.1 (Fin.last s.J)
  have h : E.P.map (fun z => (z.v (Fin.last s.J), z)) =
      E.P.map (Run.v (Fin.last s.J)) ⊗ₘ E.givenV (Fin.last s.J) :=
    hE.2.2.2.2.2.1.2.2.1 (Fin.last s.J)
  have hm : Measurable (fun z : Run s true => (z.v (Fin.last s.J), z)) := by
    unfold Run.v
    fun_prop
  have h2 := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd hm] at h2
  change E.P.map id = E.givenV (Fin.last s.J) ∘ₘ E.P.map (Run.v (Fin.last s.J)) at h2
  rw [Measure.map_id] at h2
  exact h2.symm

private theorem measurable_v_last :
    Measurable (Run.v (s := s) (ref := true) (Fin.last s.J)) := by
  unfold Run.v
  fun_prop

private theorem supported_reference (hE : E.Valid r) :
    Cal.Supported (E.P.map (Run.v (Fin.last s.J)))
      (levelSupport D r.t true (Fin.last s.J)) := by
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  exact ⟨(Measure.isProbabilityMeasure_map_iff measurable_v_last.aemeasurable).mpr this,
    hE.2.2.2.2.2.2.2.2.1 (Fin.last s.J)⟩

private theorem supported_tilt (hE : E.Valid r) (T : Measure (Run s true))
    [IsProbabilityMeasure T] (hT : T ≪ E.P) :
    Cal.Supported (T.map (Run.v (Fin.last s.J)))
      (levelSupport D r.t true (Fin.last s.J)) :=
  ⟨(Measure.isProbabilityMeasure_map_iff measurable_v_last.aemeasurable).mpr inferInstance,
    (hT.map measurable_v_last) (hE.2.2.2.2.2.2.2.2.1 (Fin.last s.J))⟩

/-- Laws with the same fine prefix integrate functions of the prefix in the same way. -/
private theorem lintegral_prefix {i : Fin (s.J+1)} {μ ν : Measure (Run s true)}
    (h : μ.map (Run.prefix i) = ν.map (Run.prefix i)) {g : Prefix s true i → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g (Run.prefix i z) ∂μ = ∫⁻ z, g (Run.prefix i z) ∂ν := by
  have hm : Measurable (Run.prefix (s := s) (ref := true) i) := by
    unfold Run.prefix
    fun_prop
  rw [← lintegral_map hg hm, ← lintegral_map hg hm, h]

/-- The space of runs is standard Borel. -/
private theorem standardBorel_run (s : Schedule) : StandardBorelSpace (Run s true) := by
  have : PolishSpace (Sph s.n) := Metric.isClosed_sphere.polishSpace
  have : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have : ∀ i, StandardBorelSpace (Level s true i) := fun i => by infer_instance
  have : ∀ i, StandardBorelSpace (VArray s true i) := fun i => by infer_instance
  have : StandardBorelSpace ((i : Fin (s.J+1)) → Level s true i) := by infer_instance
  have : StandardBorelSpace ((i : Fin (s.J+1)) → VArray s true i) := by infer_instance
  have : StandardBorelSpace (Core s true) := by infer_instance
  have : StandardBorelSpace (Draws s true) := by infer_instance
  infer_instance

private theorem offsetBox_mono {m n : ℕ} (h : m ≤ n) : offsetBox m ⊆ offsetBox n := by
  intro a ha
  have h1 := (PathBoxes.mem_offsetBox_iff m a.1 a.2).mp ha
  have hmn : (m : ℤ) ≤ n := by exact_mod_cast h
  exact (PathBoxes.mem_offsetBox_iff n a.1 a.2).mpr
    ⟨⟨(neg_le_neg hmn).trans h1.1.1, h1.1.2.trans hmn⟩,
      ⟨(neg_le_neg hmn).trans h1.2.1, h1.2.2.trans hmn⟩⟩

private theorem mem_offsetBox_radius {A : Finset (Site 0 0)} {a : Site 0 0} (ha : a ∈ A) :
    a ∈ offsetBox (offsetRadius A) := by
  have h : max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs ≤ offsetRadius A :=
    Finset.le_sup (f := fun a : Site 0 0 => max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs) ha
  obtain ⟨a₁, a₂⟩ := a
  change ℤ at a₁ a₂
  change max a₁.natAbs a₂.natAbs ≤ offsetRadius A at h
  refine (PathBoxes.mem_offsetBox_iff _ a₁ a₂).mpr ?_
  omega

private theorem bumpLag_mono {b b' : ℝ} (hb : 0 ≤ b) (h : b ≤ b') : bumpLag b ≤ bumpLag b' := by
  have h0 : 0 ≤ logScale b := Real.log_nonneg (by linarith)
  have h1 : logScale b ≤ logScale b' := Real.log_le_log (by linarith) (by linarith)
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) zero_le_two)

private theorem spinNoise_pow_four {b : ℝ} (hb : 0 ≤ b) : spinNoise b ^ 4 = b^(-(2 : ℝ)) := by
  rw [Real.rpow_neg hb, Real.rpow_two]
  unfold spinNoise
  rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hb]

/-- The discrepancies in one experiment, given the two scalar estimates and a plan for the
profiles at a set `B` of offsets which contains all sites read by the block averages. -/
private theorem of_plans (hr : r.Valid) (hE : E.Valid r) (hH : 1 ≤ s.H)
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (hac : T ≪ E.P)
    {k : ℕ} (hj : k ≤ s.J) {p : ℝ} (hp : 1 ≤ p) {Ca Cb δ lam : ℝ}
    (hCa : 0 < Ca) (hCb : 0 < Cb) (hδ : 0 < δ)
    (hlag : bumpLag (D.b (levelAt s k hj).val) ≤ k) (hlam : |lam - 1| ≤ 1/2)
    (hA : ∀ ν : Measure (Level s true (Fin.last s.J)),
      Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      fieldLpLe (E.fromEnd ν) p.toNNReal
        (fun z x => z.U D (levelAt s k hj) x - (z.v (levelAt s k hj) x : Amb s.n))
        (Ca * spinNoise (D.b (levelAt s k hj).val)))
    (hB : ∀ ν : Measure (Level s true (Fin.last s.J)),
      Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      ∀ t : Fin (s.J+1), levelAt s k hj ≤ t →
      t.val - (levelAt s k hj).val = bumpLag (D.b (levelAt s k hj).val) →
      fieldLpLe (E.fromEnd ν) p.toNNReal
        (fun z => bumpAverage s hs true r.φ (levelAt s k hj) t
          (fun x => z.U D (levelAt s k hj) x - lam • (z.v (levelAt s k hj) x : Amb s.n)))
        (Cb * (D.b (levelAt s k hj).val)^(-(2 : ℝ))))
    {A B : Finset (Site 0 0)} (hAB : A ⊆ B) {d₀ M : ℕ} (hd : A ⊆ offsetBox d₀)
    (hM : bumpLag (D.b (levelAt s k hj).val) ≤ M)
    (hbox : offsetBox (s.L^M * (d₀+1)) ⊆ B)
    {G : Finset (s.LevelSite true (Fin.last s.J))}
    (π' : G → Measure (EuclideanSpace ℝ (B × Fin s.n) × EuclideanSpace ℝ (B × Fin s.n)))
    (hπ' : ∀ x : G, Bg.IsCoupling ((E.T0 T).map (runProfile hs k hj B x.val))
      (E.P.map (runProfile hs k hj B x.val)) (π' x))
    (hcost : (∑ x : G, ∫⁻ z, edist z.1 z.2 ^ p ∂π' x) / (G.card : ℝ≥0∞) ≤
      ENNReal.ofReal (δ / ((2 : ℝ)^p * (4 : ℝ)^(p-1)))) :
    let i := levelAt s k hj
    let lag := bumpLag (D.b i.val)
    ∃ π : G → Measure (Run s true × Run s true),
      (∀ x, Bg.IsCoupling (E.Uk i T) E.P (π x)) ∧
      (∀ a ∈ A,
        (∑ x : G, ∫⁻ z,
          ENNReal.ofReal (dist (z.1.v i (placed s.L k x.val a))
            (z.2.v i (placed s.L k x.val a)))^p ∂π x) / (G.card : ℝ≥0∞) ≤
          ENNReal.ofReal ((max (4*Ca) (8*Cb) * spinNoise (D.b i.val))^p + δ)) ∧
      ∀ a ∈ A,
        (∑ x : G, ∫⁻ z,
          ENNReal.ofReal ‖bumpAverage s hs true r.φ i (levelAt s (k-lag) (by omega))
            (fun y => (z.1.v i y : Amb s.n) - (z.2.v i y : Amb s.n))
            (placed s.L (k-lag) x.val a)‖^p ∂π x) / (G.card : ℝ≥0∞) ≤
          ENNReal.ofReal ((max (4*Ca) (8*Cb) * spinNoise (D.b i.val)^4)^p + δ) := by
  intro i lag
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp' : (1 : ℝ≥0) ≤ p.toNNReal := Real.one_le_toNNReal.mpr hp
  have hpc : (p.toNNReal : ℝ) = p := Real.coe_toNNReal p hp0
  have hb : s.H ≤ D.b i.val := hE.1.2.2.2.2.2.2.2.2.2.1.2.2.1 i.val (by omega)
  have hb1 : 1 ≤ D.b i.val := hH.trans hb
  have hb0 : 0 ≤ D.b i.val := zero_le_one.trans hb1
  -- the calibration factor `b^{-ν}` is at most one
  have hn : 3 ≤ s.n := by rw [hE.1.1]; exact hr.1
  have hν : 0 ≤ spinNu s.n 1 := by
    have h3 : (3 : ℝ) ≤ s.n := by exact_mod_cast hn
    unfold spinNu harmonicExponent
    refine div_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (by linarith)) zero_le_two
    push_cast
    linarith
  have hw : ‖(D.b i.val)^(-spinNu s.n 1)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hb0 _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hb1 (neg_nonpos.mpr hν)
  -- the laws
  have : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  obtain ⟨hT0, hUk, -, -, -, -, hpre, -, -⟩ :=
    CalTiltProjection.proof r s hs D E hE T inferInstance hac i
  have hνT := supported_tilt hE T hac
  have hνP := supported_reference hE
  have hPP := fromEnd_reference hE
  have := standardBorel_run s
  have : Nonempty (Run s true) := nonempty_of_isProbabilityMeasure E.P
  -- the profile and its law
  set f : G → Run s true → EuclideanSpace ℝ (B × Fin s.n) :=
    fun x => runProfile hs k hj B x.val with hf
  have hfm : ∀ x, Measurable (f x) := fun x => measurable_runProfile hs k hj B x.val
  have hfU : ∀ x, (E.Uk i T).map (f x) = (E.T0 T).map (f x) := by
    intro x
    let g : Prefix s true i → EuclideanSpace ℝ (B × Fin s.n) := fun q =>
      WithLp.toLp 2 fun a => (s.β ^ spinNu s.n 1 •
        average s hs true 0 i (fun w => (q.1 w : Amb s.n)) (placed s.L k x.val a.1)) a.2
    have hg : Measurable g := by
      unfold g Cal.average
      fun_prop
    have hm : Measurable (Run.prefix (s := s) (ref := true) i) := by
      unfold Run.prefix
      fun_prop
    have e : f x = g ∘ Run.prefix i := rfl
    rw [e, ← Measure.map_map hg hm, ← Measure.map_map hg hm, hpre]
  have hlift : ∀ x, ∃ π : Measure (Run s true × Run s true),
      Bg.IsCoupling (E.Uk i T) E.P π ∧ π.map (Prod.map (f x) (f x)) = π' x := by
    intro x
    refine exists_coupling_lift (E.Uk i T) E.P (hfm x) (hfm x) (π' x) ?_
    rw [hfU x]
    exact hπ' x
  choose π hπ hπf using hlift
  -- the transport term
  set Tr : G → Run s true × Run s true → ℝ≥0∞ := fun x z => edist (f x z.1) (f x z.2)
    with hTr
  have hTm : ∀ x, Measurable (Tr x) := fun x =>
    ((hfm x).comp measurable_fst).edist ((hfm x).comp measurable_snd)
  have hTp : (∑ x, ∫⁻ z, Tr x z ^ p ∂π x) / (Fintype.card G : ℝ≥0∞) ≤
      ENNReal.ofReal (δ / ((2 : ℝ)^p * (4 : ℝ)^(p-1))) := by
    have e : ∀ x, ∫⁻ z, Tr x z ^ p ∂π x = ∫⁻ z, edist z.1 z.2 ^ p ∂π' x := by
      intro x
      rw [← hπf x, lintegral_map (measurable_edist.pow_const p) ((hfm x).prodMap (hfm x))]
      rfl
    simp only [e, Fintype.card_coe]
    exact hcost
  -- the two fine fields `U` differ by at most the profile distance
  have hU : ∀ (x : G) (b : Site 0 0), b ∈ B → ∀ z₁ z₂ : Run s true,
      ‖z₁.U D i (placed s.L k x.val b) - z₂.U D i (placed s.L k x.val b)‖ ≤
        ‖f x z₁ - f x z₂‖ := by
    intro x b hbB z₁ z₂
    unfold Run.U
    rw [← smul_sub, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
    exact norm_le_of_slice (f x z₁ - f x z₂) _ ⟨b, hbB⟩ fun c => rfl
  have hedist : ∀ (x : G) z, Tr x z = ENNReal.ofReal ‖f x z.1 - f x z.2‖ := fun x z => by
    rw [hTr]
    exact (edist_dist _ _).trans (by rw [dist_eq_norm])
  refine ⟨π, hπ, fun a ha => ?_, fun a ha => ?_⟩
  · set y : G → s.LevelSite true i := fun x => placed s.L k x.val a with hy
    set F : G → Run s true → ℝ≥0∞ := fun x z => ‖z.U D i (y x) - (z.v i (y x) : Amb s.n)‖ₑ
      with hF
    have hFm : ∀ x, Measurable (F x) := fun x => by
      unfold F Run.U Run.X Cal.average Run.q Run.v
      fun_prop
    have hbound : ∀ x (ν : Measure (Level s true (Fin.last s.J))),
        Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
        ∫⁻ z, F x z ^ p ∂E.fromEnd ν ≤
          ENNReal.ofReal (Ca * spinNoise (D.b i.val)) ^ p := by
      intro x ν hν'
      have h := hA ν hν' (y x)
      have := lintegral_enorm_rpow_le_of_euclidLp hp' h.1 h.2
      rwa [hpc] at this
    have hFU : ∀ x, ∫⁻ z, F x z ^ p ∂E.Uk i T ≤
        ENNReal.ofReal (Ca * spinNoise (D.b i.val)) ^ p := by
      intro x
      let g : Prefix s true i → ℝ≥0∞ := fun q =>
        ‖(D.b i.val)^(-spinNu s.n 1) • (s.β ^ spinNu s.n 1 •
            average s hs true 0 i (fun w => (q.1 w : Amb s.n)) (y x)) -
          (q.2 ⟨i, le_rfl⟩ (y x) : Amb s.n)‖ₑ ^ p
      have hg : Measurable g := by
        unfold g Cal.average
        fun_prop
      calc ∫⁻ z, F x z ^ p ∂E.Uk i T = ∫⁻ z, F x z ^ p ∂E.T0 T :=
            lintegral_prefix (i := i) hpre hg
        _ ≤ _ := hbound x _ hνT
    have hFP : ∀ x, ∫⁻ z, F x z ^ p ∂E.P ≤
        ENNReal.ofReal (Ca * spinNoise (D.b i.val)) ^ p := by
      intro x
      have h := hbound x _ hνP
      rwa [hPP] at h
    have hpt : ∀ (x : G) (z : Run s true × Run s true),
        ENNReal.ofReal (dist (z.1.v i (y x)) (z.2.v i (y x))) ≤
          1 * (F x z.1 + Tr x z + F x z.2) := by
      intro x z
      rw [one_mul, hF, hedist]
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Subtype.dist_eq, dist_eq_norm]
      have h1 := hU x a (hAB ha) z.1 z.2
      change ‖z.1.U D i (y x) - z.2.U D i (y x)‖ ≤ _ at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (z.1.v i (y x) : Amb s.n)
        (z.1.U D i (y x)) (z.2.v i (y x) : Amb s.n)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (z.1.U D i (y x))
        (z.2.U D i (y x)) (z.2.v i (y x) : Amb s.n)
      rw [norm_sub_rev (z.1.v i (y x) : Amb s.n) (z.1.U D i (y x))] at h2
      linarith
    have h := average_lintegral_rpow_le π hπ hp 1
      (ENNReal.ofReal (Ca * spinNoise (D.b i.val)))
      (ENNReal.ofReal (δ / ((2 : ℝ)^p * (4 : ℝ)^(p-1))))
      (fun x z => ENNReal.ofReal (dist (z.1.v i (y x)) (z.2.v i (y x))))
      Tr F F hFm hFm hTm hpt hFU hFP hTp
    rw [Fintype.card_coe] at h
    refine h.trans ?_
    have hg0 : 0 ≤ spinNoise (D.b i.val) := by
      unfold spinNoise
      positivity
    rw [← ENNReal.ofReal_one]
    refine constant_le hp zero_le_one one_le_two (mul_nonneg hCa.le hg0) ?_ hδ.le
    rw [mul_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hg0
  · have hk : lag ≤ k := hlag
    set t := levelAt s (k-lag) (by omega) with ht
    have htv : t.val = s.J - (k - lag) := rfl
    have hiv : i.val = s.J - k := rfl
    have hit : i ≤ t := by
      change i.val ≤ t.val
      omega
    have hti : t.val - i.val = lag := by omega
    set y : G → s.LevelSite true t := fun x => placed s.L (k-lag) x.val a with hy
    set F : G → Run s true → ℝ≥0∞ := fun x z =>
      ‖bumpAverage s hs true r.φ i t
        (fun w => z.U D i w - lam • (z.v i w : Amb s.n)) (y x)‖ₑ with hF
    have hFm : ∀ x, Measurable (F x) := fun x => by
      unfold F bumpAverage Run.U Run.X Cal.average Run.q Run.v
      fun_prop
    have hbound : ∀ x (ν : Measure (Level s true (Fin.last s.J))),
        Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
        ∫⁻ z, F x z ^ p ∂E.fromEnd ν ≤
          ENNReal.ofReal (Cb * (D.b i.val)^(-(2 : ℝ))) ^ p := by
      intro x ν hν'
      have h := hB ν hν' t hit hti (y x)
      have := lintegral_enorm_rpow_le_of_euclidLp hp' h.1 h.2
      rwa [hpc] at this
    have hFU : ∀ x, ∫⁻ z, F x z ^ p ∂E.Uk i T ≤
        ENNReal.ofReal (Cb * (D.b i.val)^(-(2 : ℝ))) ^ p := by
      intro x
      let g : Prefix s true i → ℝ≥0∞ := fun q =>
        ‖bumpAverage s hs true r.φ i t (fun w =>
          (D.b i.val)^(-spinNu s.n 1) • (s.β ^ spinNu s.n 1 •
              average s hs true 0 i (fun u => (q.1 u : Amb s.n)) w) -
            lam • (q.2 ⟨i, le_rfl⟩ w : Amb s.n)) (y x)‖ₑ ^ p
      have hg : Measurable g := by
        unfold g bumpAverage Cal.average
        fun_prop
      calc ∫⁻ z, F x z ^ p ∂E.Uk i T = ∫⁻ z, F x z ^ p ∂E.T0 T :=
            lintegral_prefix (i := i) hpre hg
        _ ≤ _ := hbound x _ hνT
    have hFP : ∀ x, ∫⁻ z, F x z ^ p ∂E.P ≤
        ENNReal.ofReal (Cb * (D.b i.val)^(-(2 : ℝ))) ^ p := by
      intro x
      have h := hbound x _ hνP
      rwa [hPP] at h
    have hlam0 : 1/2 ≤ lam := by
      have := (abs_le.mp hlam).1
      linarith
    have hinv : ‖lam⁻¹‖ ≤ 2 := by
      rw [norm_inv, Real.norm_of_nonneg (by linarith)]
      exact inv_le_of_inv_le₀ two_pos (by linarith)
    -- only the sites below the block are read
    have hread : ∀ (x : G) (z₁ z₂ : Run s true),
        ‖bumpAverage s hs true r.φ i t (fun w => z₁.U D i w - z₂.U D i w) (y x)‖ ≤
          ‖f x z₁ - f x z₂‖ := by
      intro x z₁ z₂
      have hL : 10 ≤ s.L := by rw [hE.1.2.1]; exact hr.2.1
      refine norm_bumpAverage_le_of_ancestor hs hr.2.2.2.1
        (fun k => (hE.1.2.2.2.2.2.2.2.2.1 true k).1) hL hit _ _ fun w hw' => ?_
      have htk : s.J - t.val = k - lag := by omega
      obtain ⟨b, hbm, rfl⟩ := exists_offset_of_ancestor hs x.val hit (hd ha) w
        (by rw [htk]; exact hw')
      have hik : s.J - i.val = k := by omega
      rw [hik]
      refine hU x b (hbox (offsetBox_mono ?_ hbm)) z₁ z₂
      rw [hti]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hM)
    have hsplit : ∀ (x : G) (z₁ z₂ : Run s true),
        bumpAverage s hs true r.φ i t
            (fun w => (z₁.v i w : Amb s.n) - (z₂.v i w : Amb s.n)) (y x) =
          lam⁻¹ • (bumpAverage s hs true r.φ i t
              (fun w => z₂.U D i w - lam • (z₂.v i w : Amb s.n)) (y x) -
            bumpAverage s hs true r.φ i t
              (fun w => z₁.U D i w - lam • (z₁.v i w : Amb s.n)) (y x) +
            bumpAverage s hs true r.φ i t (fun w => z₁.U D i w - z₂.U D i w) (y x)) := by
      intro x z₁ z₂
      unfold bumpAverage
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← smul_sub, ← smul_add, smul_comm lam⁻¹]
      congr 1
      have e : z₂.U D i w - lam • (z₂.v i w : Amb s.n) -
            (z₁.U D i w - lam • (z₁.v i w : Amb s.n)) + (z₁.U D i w - z₂.U D i w) =
          lam • ((z₁.v i w : Amb s.n) - (z₂.v i w : Amb s.n)) := by module
      rw [e, inv_smul_smul₀ (by linarith : lam ≠ 0)]
    have hpt : ∀ (x : G) (z : Run s true × Run s true),
        ‖bumpAverage s hs true r.φ i t
          (fun w => (z.1.v i w : Amb s.n) - (z.2.v i w : Amb s.n)) (y x)‖ₑ ≤
          2 * (F x z.1 + Tr x z + F x z.2) := by
      intro x z
      rw [hF, hedist]
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]
      have two : ∀ a : ℝ, ENNReal.ofReal (2 * a) = 2 * ENNReal.ofReal a := fun a => by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal ?_) (two _)
      rw [hsplit, norm_smul]
      refine mul_le_mul hinv ?_ (norm_nonneg _) zero_le_two
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_sub_le _ _) (hread x z.1 z.2)).trans (le_of_eq ?_)
      ring
    have h := average_lintegral_rpow_le π hπ hp 2
      (ENNReal.ofReal (Cb * (D.b i.val)^(-(2 : ℝ))))
      (ENNReal.ofReal (δ / ((2 : ℝ)^p * (4 : ℝ)^(p-1))))
      (fun x z => ‖bumpAverage s hs true r.φ i t
        (fun w => (z.1.v i w : Amb s.n) - (z.2.v i w : Amb s.n)) (y x)‖ₑ)
      Tr F F hFm hFm hTm hpt hFU hFP hTp
    rw [Fintype.card_coe] at h
    simp only [ofReal_norm]
    refine h.trans ?_
    have hg0 : 0 ≤ (D.b i.val)^(-(2 : ℝ)) := Real.rpow_nonneg hb0 _
    rw [show (2 : ℝ≥0∞) ^ p = ENNReal.ofReal 2 ^ p by norm_num, spinNoise_pow_four hb0]
    refine constant_le hp zero_le_two le_rfl (mul_nonneg hCb.le hg0) ?_ hδ.le
    rw [show 4 * 2 * (Cb * D.b i.val ^ (-(2 : ℝ))) = (8 * Cb) * D.b i.val ^ (-(2 : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hg0

/-- `TiltInitialCoupling` (P2:L5615–5633) from the transport of the profile moments and the two
scalar approximations. -/
theorem proof_of (h₁ : TiltMomentTransport.Stmt) (h₂ : CalScalarApprox.Stmt)
    (h₃ : CalScalarBump.Stmt) : TiltInitialCoupling.Stmt := by
  unfold TiltInitialCoupling.Stmt Tilt.ForLargeRules
  unfold TiltMomentTransport.Stmt Tilt.ForLargeRules at h₁
  unfold CalScalarApprox.Stmt at h₂
  unfold CalScalarBump.Stmt at h₃
  refine calRules_mono ?_ (calRules_and h₁ (calRules_and h₂ h₃))
  rintro r hr ⟨hT, hA, hB⟩ hfree
  obtain ⟨HT, hHT, hT⟩ := hT hfree
  obtain ⟨HA, -, hA⟩ := hA
  obtain ⟨HB, -, hB⟩ := hB
  refine ⟨max HT (max HA HB), hHT.trans (le_max_left _ _), fun H hH p hp => ?_⟩
  have hH1 : 1 ≤ H := (hHT.trans (le_max_left _ _)).trans hH
  have hHT' : HT ≤ H := (le_max_left _ _).trans hH
  have hHA' : HA ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hHB' : HB ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have hp' : (1 : ℝ≥0) ≤ p.toNNReal := Real.one_le_toNNReal.mpr hp
  obtain ⟨Ca, hCa, hA⟩ := hA H hHA' p.toNNReal hp'
  obtain ⟨lam, hlam, hbump⟩ := hB H hHB'
  obtain ⟨Cb, hCb, k₁, hbump⟩ := hbump p.toNNReal hp' 2 two_pos
  obtain ⟨k₂, hlam⟩ := hlam (1/2) (by norm_num)
  refine ⟨max (4*Ca) (8*Cb), max k₁ k₂, lt_max_of_lt_left (by positivity),
    fun k hk A hAne δ hδ => ?_⟩
  set d₀ := offsetRadius A with hd₀
  set M := bumpLag (r.CL * (H + k)) with hM
  set B := offsetBox (r.L^M * (d₀+1)) with hBdef
  have hL1 : 1 ≤ r.L := le_trans (by norm_num) hr.2.1
  have hAB : A ⊆ B := by
    intro a ha
    refine offsetBox_mono ?_ (mem_offsetBox_radius ha)
    exact (Nat.le_succ d₀).trans (Nat.le_mul_of_pos_left _ (pow_pos hL1 M))
  have hτ : 0 < δ / ((2 : ℝ)^p * (4 : ℝ)^(p-1)) :=
    div_pos hδ (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (by norm_num) _))
  obtain ⟨h₀, β₀, ε, e1, e2, e3, hU⟩ := hT H hHT' k B (hAne.mono hAB) p hp _ hτ
  refine ⟨h₀, β₀, ε, e1, e2, e3, fun s hs D hsH hβ hj E hE hPS o h hh hh' T _ hkl => ?_⟩
  obtain ⟨π', hπ', hcost⟩ := hU s hs D hsH hβ hj E hE hPS o h hh hh' T hkl
  have hac : T ≪ E.P :=
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl)).1
  have hi : depth (levelAt s k hj) = k := by
    change s.J - (s.J - k) = k
    omega
  have hcal := hlam s hs D hsH E hE (levelAt s k hj)
    (by rw [hi]; exact (le_max_right _ _).trans hk)
  have hlag : bumpLag (D.b (levelAt s k hj).val) ≤ k := hcal.1.trans_eq hi
  have hclock := hE.1.2.2.2.2.2.2.2.2.2.1
  have hb : s.H ≤ D.b (levelAt s k hj).val :=
    hclock.2.2.1 _ (Nat.lt_succ_iff.mp (levelAt s k hj).isLt)
  have hbM : bumpLag (D.b (levelAt s k hj).val) ≤ M := by
    refine bumpLag_mono (by linarith) ?_
    have hc := (hclock.2.2.2.2.1 _ (Nat.lt_succ_iff.mp (levelAt s k hj).isLt)).2.2
    have he : s.J - (levelAt s k hj).val = k := hi
    rwa [he, hsH] at hc
  have hbox : offsetBox (s.L^M * (d₀+1)) ⊆ B := by
    rw [hE.1.2.1]
  have := of_plans hr hE (by rw [hsH]; exact hH1) T hac hj hp hCa hCb hδ hlag hcal.2
    (fun ν hν => hA s hs D hsH E hE ν hν _)
    (fun ν hν t ht htl => hbump s hs D hsH E hE ν hν _ t
      (by rw [hi]; exact (le_max_left _ _).trans hk) ht htl)
    hAB (fun a ha => mem_offsetBox_radius ha) hbM hbox π' hπ' hcost
  exact ⟨hlag, this⟩

end SigmaModel.TiltInitialCoupling
