module

public import SigmaModel.Statements.Stiff.RegularAssembly
public import SigmaModel.Statements.Euclid.Response
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Envelopes
public import SigmaModel.Proofs.Euclid.Trees.Assembly
public import SigmaModel.Proofs.Euclid.TreeSums.Summation
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
public import SigmaModel.Proofs.Pred.Distance.GridDistance
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry

/-!
# `RegularJetEstimate`: decay of the jets of the free energy

P2:L2637–2641 and L2736. The response trees of `EuclidLogTree` for the conditional potential at
the constant field, with the jet bounds of `RegularDerivatives`, the Hessian range and the tail
of `ConditionalInverse` and the family of `RegularFamily`, give the decay of all derivatives of
the free energy through order six in the diameter of the coarse sites. The rate precedes the
side; the constant is arbitrary among those independent of the strength and the volume.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactMinimumTools
open scoped ENNReal NNReal

namespace SigmaModel.RegularJetEstimate

variable {d : ℕ} {g : Grid}

/-- The tail of the conditional law gives a moment of order twelve of each squared coordinate. -/
theorem eLpNorm_site_sq {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Grid) (μ : Measure (EuclidCoords g.X d))
      (z0 : EuclidCoords g.X d) (x : g.X), IsProbabilityMeasure μ → ‖euclidSite z0 x‖ ≤ 1 →
      (∀ u : ℝ, 0 ≤ u → μ {z | u < ‖euclidSite (z - z0) x‖} ≤
        ENNReal.ofReal (A * Real.exp (-c * u^2))) →
      eLpNorm (fun z => ‖euclidSite z x‖^2) 12 μ ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, h⟩ := moment_of_tail hA hc (q := 24) (by norm_num)
  refine ⟨2 * (1 + K) + 2, by positivity, ?_⟩
  intro g μ z0 x hμ hz0 htail
  let f : EuclidCoords g.X d → ℝ := fun z => ‖euclidSite (z - z0) x‖
  have hfc : Continuous f := by
    unfold f euclidSite
    fun_prop
  have hsc : Continuous (fun z : EuclidCoords g.X d => ‖euclidSite z x‖^2) := by
    unfold euclidSite
    fun_prop
  have hm := h μ f (fun _ => norm_nonneg _) hfc.measurable.aemeasurable htail
  have h1 : eLpNorm (fun z => f z ^ 2) 12 μ ≤ ENNReal.ofReal (1 + K) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (show AEStronglyMeasurable (fun z => f z ^ 2) μ from (hfc.pow 2).aestronglyMeasurable)]
    have he : (fun z => ‖f z ^ 2‖ₑ ^ (12 : ℝ≥0∞).toReal) =
        fun z => ENNReal.ofReal (f z ^ (24 : ℝ)) := by
      funext z
      have hf : 0 ≤ f z := norm_nonneg _
      rw [Real.enorm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        ← pow_mul]
    rw [he, ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow (hm.trans (ENNReal.ofReal_le_ofReal
      (show K ≤ (1 + K)^(12 : ℕ) from ?_))) (by norm_num)).trans (le_of_eq ?_)
    · exact (le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (by linarith) (by norm_num))
    · rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
  have h2 : eLpNorm (fun z => ‖euclidSite z x‖^2) 12 μ ≤
      eLpNorm (fun z => (2 : ℝ) • f z ^ 2 + 2) 12 μ := by
    refine eLpNorm_mono_real hsc.aestronglyMeasurable fun z => ?_
    have hz : euclidSite (z - z0) x = euclidSite z x - euclidSite z0 x := rfl
    have h3 : ‖euclidSite z x‖ ≤ f z + 1 := by
      have h4 := norm_le_norm_sub_add (euclidSite z x) (euclidSite z0 x)
      rw [← hz] at h4
      exact h4.trans (add_le_add le_rfl hz0)
    rw [Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul]
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (f z - 1)]
  refine h2.trans ((eLpNorm_add_le (f := fun z => (2 : ℝ) • f z ^ 2) (g := fun _ => (2 : ℝ))
    (by norm_num)).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine add_le_add ?_ ?_
  · change eLpNorm ((2 : ℝ) • fun z => f z ^ 2) 12 μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num)]
    exact mul_le_mul' le_rfl h1
  · rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg (by norm_num)]

/-- Jets of the potential with derivatives listed in any order, anchored at the first one. -/
theorem jet_list_bound (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    {C rate : ℝ}
    (h : ∀ z : EuclidCoords g.X d, ∀ m : ℕ, m ≤ 7 →
      ∀ (I : Fin (m+1) → g.X ⊕ g.Y) (v : Fin (m+1) → Amb d × Amb (d+1)),
        (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
        |conditionalJet (D.family V E none) V z I v| ≤
          C * (1 + ∑ x, Real.exp (-rate * siteDist (blockLabel g (I 0)) (g.index x)) *
            ‖euclidSite z x‖^2) * Real.exp (-rate * diameter (blockLabel g ∘ I)))
    (z : EuclidCoords g.X d) (p : (g.X ⊕ g.Y) × (Amb d × Amb (d+1)))
    (l : List ((g.X ⊕ g.Y) × (Amb d × Amb (d+1)))) (hl : l.length ≤ 7)
    (hv : ∀ q ∈ p :: l, ‖q.2.1‖ ≤ 1 ∧ ‖q.2.2‖ ≤ 1) :
    |conditionalJet (D.family V E none) V z
        (fun i : Fin (p :: l).length => ((p :: l).get i).1)
        (fun i => ((p :: l).get i).2)| ≤
      C * (1 + ∑ x, Real.exp (-rate * siteDist (blockLabel g p.1) (g.index x)) *
          ‖euclidSite z x‖^2) *
        Real.exp (-rate * diameter (blockLabel g ∘
          fun i : Fin (p :: l).length => ((p :: l).get i).1)) :=
  h z l.length hl (fun i => ((p :: l).get i).1) (fun i => ((p :: l).get i).2)
    fun _ => hv _ (List.get_mem _ _)

/-- The tree expansion with a single envelope, bounded in terms of the external diameter. -/
theorem majorant_bound {κ : Type} [Fintype κ] [DecidableEq κ]
    (hg : g.Legal) {γ a M η Q Kc : ℝ} {m : ℕ} (hm : 2 ≤ m) (hγ : 0 < γ) (ha : 0 < a)
    (hM : 0 ≤ M) (hη : 0 < η) (hQ : 1 ≤ Q) (hK : 0 ≤ Kc) (site : κ → g.Y)
    (label : Fin m → κ) (A : List κ → List g.X → ℝ) :
    letI := siteMetric g.fine
    letI := siteMetric g.coarse
    let r := min η (euclidRate γ a M / (g.L : ℝ)⁻¹)
    0 < r →
    (∀ J C, 0 ≤ A J C) →
    (∀ J C, A J C ≤ Kc * Real.exp (-η * euclidDiameter (J.map site ++ C.map g.index))) →
    (∀ x : g.Y, ∑ y : g.X, Real.exp (-(r / (4*m)) * dist x (g.index y)) ≤ Q) →
    euclidTreeMajorant d label (euclidKernel γ a M) A ≤
      (∑ v ∈ Finset.Icc 2 (2*m), (Fintype.card (Fin v → Fin v) : ℝ) *
        (Fintype.card (Fin m → Fin v)) *
        (((d : ℝ)^2 * (2/γ) * Real.exp (r * 2) * Q^2)^(v-1) * Kc^v)) *
      Real.exp (-(r / (4*m)) * euclidDiameter ((List.ofFn label).map site)) := by
  classical
  let := siteMetric g.fine
  let := siteMetric g.coarse
  intro r hr hA0 hA hmass
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (by omega : 0 < g.L)
  have hmetric : ∀ x y : g.X, dist (g.index x) (g.index y) ≤ 2 + (g.L : ℝ)⁻¹ * dist x y := by
    intro x y
    have h := (CutGridDistance.proof.1 g hg).1 x y
    change (siteDist (g.index x) (g.index y) : ℝ) ≤ 2 + (g.L : ℝ)⁻¹ * siteDist x y
    have h2 : (siteDist (g.index x) (g.index y) : ℝ) - 2 ≤ (g.L : ℝ)⁻¹ * siteDist x y := by
      rw [inv_mul_eq_div, le_div_iff₀ hL, mul_comm]
      exact h
    linarith
  set E := Real.exp (-(r / (4*m)) * euclidDiameter ((List.ofFn label).map site)) with hE
  unfold euclidTreeMajorant
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1
  set P := (d : ℝ)^2 * (2/γ) * Real.exp (r * 2) * Q^2 with hP
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  have hterm : ∀ (parent : Fin v → Fin v) (loc : Fin m → Fin v),
      (if EuclidTreeValid parent loc then
        euclidTreeWeight d parent loc label (euclidKernel γ a M) A else 0) ≤
      P^(v-1) * Kc^v * E := by
    intro parent loc
    by_cases ht : EuclidTreeValid parent loc
    · rw [ite_eq_left ht]
      have h := EuclidTreeSummation.proof d v m γ a M η 2 (g.L : ℝ)⁻¹ Q g.index site hm hv2
        hγ ha hM hη zero_le_two (inv_pos.mpr hL) hQ hmetric hmass parent loc label ht A
        (fun _ => Kc) (fun _ => hK) hA0 (fun _ J C _ _ => hA J C)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
    · rw [ite_eq_right ht]
      exact mul_nonneg (mul_nonneg (pow_nonneg hP0 _) (pow_nonneg hK _)) (Real.exp_nonneg _)
  refine (Finset.sum_le_sum fun parent _ => Finset.sum_le_sum fun loc _ =>
    hterm parent loc).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- A jet in arbitrary unit directions is controlled by the jets in the basis directions. -/
theorem abs_jet_le_basis {Y : Type} [Fintype Y] [DecidableEq Y] {n k : ℕ}
    (Φ : Config Y n → ℝ) (q : Config Y n) (J : Fin k → Y) {B : ℝ}
    (h : ∀ c : Fin k → Fin n,
      |jet Φ q J (fun i => EuclideanSpace.single (c i) 1)| ≤ B)
    (v : Fin k → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |jet Φ q J v| ≤ (n : ℝ)^k * B := by
  set T := iteratedFDeriv ℝ k (normalizedExtension Φ) (fun x => (q x : Amb n)) with hT
  have hsingle : ∀ i, (Pi.single (J i) (v i) : Y → Amb n) =
      ∑ c, v i c • Pi.single (J i) (EuclideanSpace.single c 1) := by
    intro i
    have h1 : v i = ∑ c, v i c • EuclideanSpace.single c (1 : ℝ) := by
      have h2 := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v i)
      simpa using h2.symm
    conv_lhs => rw [h1]
    rw [← LinearMap.single_apply ℝ (fun _ : Y => Amb n), map_sum]
    simp only [map_smul, LinearMap.single_apply]
  have hexp : jet Φ q J v = ∑ c : Fin k → Fin n,
      (∏ i, v i (c i)) * jet Φ q J (fun i => EuclideanSpace.single (c i) 1) := by
    change T (fun i => Pi.single (J i) (v i)) = _
    simp only [hsingle]
    rw [← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have hB : ∀ c : Fin k → Fin n,
      |(∏ i, v i (c i)) * jet Φ q J (fun i => EuclideanSpace.single (c i) 1)| ≤ B := by
    intro c
    have h1 : |∏ i, v i (c i)| ≤ 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v i) (c i)).trans (hv i)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (h c)
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => hB c).trans
    (le_of_eq ?_))
  simp

/-- The decay of the derivatives of the free energy at the constant field. -/
theorem free_energy_decay (hR : RegularDerivatives.Stmt) (hI : ConditionalInverse.Stmt)
    (hF : RegularFamily.Stmt) :
    ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
    ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
    ∃ rate : ℝ, 0 < rate ∧
    ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
    ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∀ M' p Cc ac : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac →
    ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
    ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
    ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
    ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
    ∃ b₀ CA : ℝ, 1 ≤ b₀ ∧ 0 < CA ∧
    ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
      D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
      HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
      D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
      ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∀ (J : Fin k → g.Y) (v : Fin k → Amb (d+1)),
        (∀ i, ‖v i‖ ≤ 1) →
        |jet (D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none)
          (fun _ => poleSpin d) J v| ≤ CA * Real.exp (-rate * diameter J) := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨ρD, hρD, hR⟩ := hR d hd φ hφ c B a vh hc hB ha hvh trunc
  obtain ⟨cI, CI, hcI, _, hCI, hI⟩ := hI d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨cF, hcF, hF⟩ := hF d hd φ hφ c B a vh hc hB ha hvh trunc radial
  set r0 := min cI (Real.sqrt (cF / (2 * (CI + 1)))) with hr0
  have hr0pos : 0 < r0 := lt_min hcI (Real.sqrt_pos.mpr (by positivity))
  set r := min ρD r0 with hr
  have hrpos : 0 < r := lt_min hρD hr0pos
  refine ⟨r / 24, by positivity, ?_⟩
  intro csp hcsp
  obtain ⟨L₁, hL₁, hR⟩ := hR csp hcsp
  obtain ⟨L₂, _, hI⟩ := hI csp hcsp
  obtain ⟨L₃, _, hF⟩ := hF csp hcsp
  refine ⟨L₁ + L₂ + L₃, by omega, fun L hL hLc M hM M' p Cc ac hM' hp hCc hac => ?_⟩
  set Mx := ∑ k ∈ Finset.range 9, M k with hMx
  have hMx0 : 0 < Mx := Finset.sum_pos (fun k _ => hM k) (by simp)
  obtain ⟨τ₁, σ₁, ht1, ht1', hs1, hs1', hR⟩ :=
    hR L (by omega) hLc M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τ₂, σ₂, CL, cL, ht2, _, hs2, _, hCL, hcL, hI⟩ :=
    hI L (by omega) hLc Mx M' p Cc ac hMx0 hM' hp hCc hac
  obtain ⟨τ₃, σ₃, ht3, _, hs3, _, hF⟩ := hF L (by omega) hLc M hM M' p Cc ac hM' hp hCc hac
  refine ⟨min τ₁ (min τ₂ τ₃), min σ₁ (min σ₂ σ₃), lt_min ht1 (lt_min ht2 ht3),
    (min_le_left _ _).trans_lt ht1', lt_min hs1 (lt_min hs2 hs3),
    (min_le_left _ _).trans_lt hs1', fun tests hv hrad penCut wallCut j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨CD, hCD, hR⟩ := hR tests hv (hrad.mono (min_le_left _ _) (min_le_left _ _))
  obtain ⟨b₂, hb₂, N₂, _, Cp, cp, _, hI⟩ := hI tests hv
    (hrad.mono ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))) penCut wallCut j Ader Ch ch 1 hCh hch
    one_pos
  obtain ⟨b₃, hb₃, N₃, _, hF⟩ := hF tests hv
    (hrad.mono ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))) penCut wallCut j Ader Ch ch hCh hch
  have hτ1 : tests.τ < 1 := (hrad.2.1.trans (min_le_left _ _)).trans_lt ht1'
  have hτ0 : 0 < tests.τ := hrad.1
  obtain ⟨Km, hKm, hmom⟩ := eLpNorm_site_sq (d := d) hCL.le hcL
  set S1 := DriftHighPrediction.latticeExpSum ρD with hS1
  set S2 := DriftHighPrediction.latticeExpSum (r/24) with hS2
  have hS10 : 0 < S1 := DriftHighPrediction.latticeExpSum_pos hρD
  have hS20 : 0 < S2 := DriftHighPrediction.latticeExpSum_pos (by positivity)
  set Kc := CD * (1 + ((L+1 : ℕ) : ℝ)^2 * S1 * Km) with hKc
  have hKc0 : 0 < Kc := by
    rw [hKc]
    have : 0 ≤ ((L+1 : ℕ) : ℝ)^2 * S1 * Km := by positivity
    exact mul_pos hCD (by linarith)
  set Q := max 1 (((L+1 : ℕ) : ℝ)^2 * S2) with hQ
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  set γF := cF / (L : ℝ)^2 with hγF
  have hγ0 : 0 < γF := by positivity
  set P := (d : ℝ)^2 * (2/γF) * Real.exp (r * 2) * Q^2 with hP
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  set N : ℕ → ℝ := fun k => ∑ v ∈ Finset.Icc 2 (2*k), (Fintype.card (Fin v → Fin v) : ℝ) *
    (Fintype.card (Fin k → Fin v)) * (P^(v-1) * Kc^v) with hN
  have hN0 : ∀ k, 0 ≤ N k := fun k => Finset.sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg hP0 _) (pow_nonneg hKc0.le _))
  set T := Kc + ∑ k ∈ Finset.range 7, N k with hT
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range 7, N k := Finset.sum_nonneg fun k _ => hN0 k
  have hT0 : 0 < T := by
    rw [hT]
    linarith
  refine ⟨max 1 (max b₂ b₃), ((d+1 : ℕ) : ℝ)^6 * T, le_max_left _ _, by positivity, ?_⟩
  intro g hg D hDφ hDt hDtr hDr hDp hDw hb hin k hk1 hk6 J v hv1
  have hb1 : 1 ≤ D.b := (le_max_left _ _).trans hb
  have hbpos : 0 < D.b := by linarith
  have hgl : g.Legal := hin.1
  have hgL : (g.L : ℝ) = L := by exact_mod_cast hg
  have hPr : D.Precision c B a := hin.2.2.2.1
  set V0 : Config g.Y (d+1) := fun _ => poleSpin d with hV0
  set E0 := poleFrame d g.X with hE0
  have hV : V0 ∈ chart (2*D.tests.τ) := by
    rw [hDt]
    exact pole_mem_chart (by positivity)
  have hV' : V0 ∈ chart (2*tests.τ) := pole_mem_chart (by positivity)
  have hframe : Stiff.IsFrame (D.pred V0) E0 := isFrame_pole D hPr
  have hinM : D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => Mx) Ader j := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hin
    refine ⟨h1, h2, h3, h4, h5, ⟨h6.1, h6.2.1, h6.2.2.1, fun m hm1 hm8 I w hw q hq => ?_⟩, h7⟩
    have h := h6.2.2.2 m hm1 hm8 I w hw q hq
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)), h.2⟩
    exact Finset.single_le_sum (fun i _ => (hM i).le)
      (Finset.mem_range.mpr (by omega : max 4 m < 9))
  -- the inverse estimates at the constant field
  obtain ⟨_, _, hI⟩ := hI g hg D hDφ hDt hDtr hDr hDw hDp
    (((le_max_left _ _).trans (le_max_right _ _)).trans hb) hinM V0 hV'
  obtain ⟨zstar, _, _, hz, hN', _⟩ := hI E0 hframe
  obtain ⟨_, hrange, _, _, hprob, htail, _⟩ := hN' none (fun m h => by cases h)
  -- the family at the constant field
  obtain ⟨⟨U, hU, hfam⟩, hjets, hpartial⟩ := hF g hg D hDφ hDt hDtr hDr hDp hDw
    (((le_max_right _ _).trans (le_max_right _ _)).trans hb) hin V0 hV' E0 hframe none
    (fun m h => by cases h)
  set W := D.ambientFamily V0 E0 none with hW
  set θ0 := fieldCoord V0 with hθ0
  have hW0 : W θ0 = D.W V0 E0 := ambientFamily_pole D hPr
  set μ := euclidLaw D.b (W θ0) with hμ
  have hμ' : μ = euclidLaw D.b (D.W V0 E0) := by rw [hμ, hW0]
  have : IsProbabilityMeasure μ := by rw [hμ']; exact hprob
  -- moments of the weight in the jet bound
  have hz1 : ∀ x, ‖euclidSite zstar x‖ ≤ 1 := fun x =>
    (hz x).2.le.trans (by linarith)
  have hsq : ∀ x, eLpNorm (fun z => ‖euclidSite z x‖^2) 12 μ ≤ ENNReal.ofReal Km := by
    intro x
    refine hmom g μ zstar x inferInstance (hz1 x) fun u hu => ?_
    rw [hμ']
    refine (htail x u hu).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCL.le))
    have : cL * u^2 ≤ cL * D.b * u^2 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hcL.le hb1) (sq_nonneg _)
    linarith
  have hcard : ∀ (ρ : ℝ), 0 < ρ → ∀ Y0 : g.Y,
      ∑ x, Real.exp (-ρ * siteDist (g.index x) Y0) ≤
        ((L+1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum ρ := by
    intro ρ hρ Y0
    have h := fine_exp_mass g ((g.L+1)^2)
      (fun Y => CompactMinimumComparison.block_card_bound g hgl Y) hρ Y0
    rw [hg] at h
    simpa only [Nat.cast_pow] using h
  set S : g.Y → EuclidCoords g.X d → ℝ := fun Y0 z =>
    1 + ∑ x, Real.exp (-ρD * siteDist Y0 (g.index x)) * ‖euclidSite z x‖^2 with hSdef
  have hsc : ∀ x : g.X, Continuous (fun z : EuclidCoords g.X d => ‖euclidSite z x‖^2) := by
    intro x
    unfold euclidSite
    fun_prop
  have hSnorm : ∀ Y0, eLpNorm (S Y0) 12 μ ≤
      ENNReal.ofReal (1 + ((L+1 : ℕ) : ℝ)^2 * S1 * Km) := by
    intro Y0
    set w : g.X → ℝ := fun x => Real.exp (-ρD * siteDist Y0 (g.index x)) with hw
    have hw0 : ∀ x, 0 ≤ w x := fun x => Real.exp_nonneg _
    have hwsum : ∑ x, w x ≤ ((L+1 : ℕ) : ℝ)^2 * S1 := by
      have h := hcard ρD hρD Y0
      simpa only [hw, Bg.PathGeometry.dist_comm Y0] using h
    have hsplit : S Y0 = (fun _ => (1 : ℝ)) +
        ∑ x, w x • fun z : EuclidCoords g.X d => ‖euclidSite z x‖^2 := by
      funext z
      simp [hSdef, hw]
    rw [hsplit, ENNReal.ofReal_add zero_le_one (by positivity)]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ,
        ENNReal.one_rpow, mul_one]
      simp
    · refine (eLpNorm_sum_le (by norm_num)).trans ?_
      have h1 : ∀ x, eLpNorm (w x • fun z : EuclidCoords g.X d => ‖euclidSite z x‖^2) 12 μ ≤
          ENNReal.ofReal (w x * Km) := by
        intro x
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hw0 x), ENNReal.ofReal_mul (hw0 x)]
        exact mul_le_mul' le_rfl (hsq x)
      refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hw0 x) hKm, ← Finset.sum_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hwsum hKm)
  -- the envelope
  let := siteMetric g.fine
  let := siteMetric g.coarse
  set site : g.Y × Fin (d+1) → g.Y := Prod.fst with hsite
  set A : List (g.Y × Fin (d+1)) → List g.X → ℝ := fun Js Cs =>
    Kc * Real.exp (-ρD * euclidDiameter (Js.map site ++ Cs.map g.index)) with hA
  have hA0 : ∀ Js Cs, 0 ≤ A Js Cs := fun _ _ => mul_nonneg hKc0.le (Real.exp_nonneg _)
  have hjet : ∀ (Js : List (g.Y × Fin (d+1))) (Cs : List (EuclidCoord g.X d)),
      1 ≤ Js.length + Cs.length → Js.length + Cs.length ≤ 6 →
      MemLp (euclidJet W Js Cs θ0) 12 μ ∧
      eLpNorm (euclidJet W Js Cs θ0) 12 μ ≤ ENNReal.ofReal (A Js (Cs.map Prod.fst)) := by
    intro Js Cs h1 h6
    have hmeas : AEStronglyMeasurable (euclidJet W Js Cs θ0) μ :=
      (EuclidFamilyJets.proof d U W hfam.1 θ0 hU Js Cs).1.continuous.aestronglyMeasurable
    have hlen : (mixedLabels Js Cs).length = Js.length + Cs.length := by
      simp [mixedLabels]
    obtain ⟨q, l, hql⟩ : ∃ q l, mixedLabels Js Cs = q :: l := by
      cases h : mixedLabels Js Cs with
      | nil =>
        rw [h, List.length_nil] at hlen
        omega
      | cons q l => exact ⟨q, l, rfl⟩
    have hunit : ∀ t ∈ mixedLabels Js Cs, ‖t.2.1‖ ≤ 1 ∧ ‖t.2.2‖ ≤ 1 := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
        simp
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
        simp
    have hblock : ∀ (i : Fin (mixedLabels Js Cs).length),
        blockLabel g ((mixedLabels Js Cs).get i).1 ∈
          Js.map site ++ (Cs.map Prod.fst).map g.index := by
      intro i
      have hmem := List.get_mem (mixedLabels Js Cs) i
      rcases List.mem_append.mp hmem with ht | ht
      · obtain ⟨s, hs, he⟩ := List.mem_map.mp ht
        rw [← he]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      · obtain ⟨s, hs, he⟩ := List.mem_map.mp ht
        rw [← he]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨s.1, List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩)
    have hpt : ∀ z, ‖euclidJet W Js Cs θ0 z‖ ≤
        (CD * Real.exp (-ρD * euclidDiameter (Js.map site ++ (Cs.map Prod.fst).map g.index))) *
          S (blockLabel g q.1) z := by
      intro z
      have hj := hjets Js Cs z
      have hbd : ∀ (l' : List ((g.X ⊕ g.Y) × (Amb d × Amb (d+1)))), l' = mixedLabels Js Cs →
          |conditionalJet (D.family V0 E0 none) V0 z (fun i : Fin l'.length => (l'.get i).1)
            (fun i => (l'.get i).2)| ≤
          CD * S (blockLabel g q.1) z *
            Real.exp (-ρD * euclidDiameter (Js.map site ++ (Cs.map Prod.fst).map g.index)) := by
        intro l' hl'
        rw [hql] at hl'
        subst hl'
        have hl7 : l.length ≤ 7 := by
          have h := hlen
          rw [hql, List.length_cons] at h
          omega
        have hb := jet_list_bound D V0 E0
          (fun z m hm I w hw => hR j Ader Ch ch hCh hch g hg D hDφ hDt hDtr hin V0 hV' E0 hframe
            z m hm I w hw) z q l hl7 (hql ▸ hunit)
        refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
        · refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hρD.le)
          refine euclidDiameter_le' (Nat.cast_nonneg _) fun x hx y hy => ?_
          have hmem : ∀ t ∈ Js.map site ++ (Cs.map Prod.fst).map g.index,
              ∃ i : Fin (q :: l).length, t = blockLabel g ((q :: l).get i).1 := by
            intro t ht
            have h3 : t ∈ (mixedLabels Js Cs).map fun s => blockLabel g s.1 := by
              simpa [mixedLabels, blockLabel, Function.comp_def, hsite] using ht
            rw [hql] at h3
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h3
            obtain ⟨i, rfl⟩ := List.get_of_mem hs
            exact ⟨i, rfl⟩
          obtain ⟨i, rfl⟩ := hmem x hx
          obtain ⟨i', rfl⟩ := hmem y hy
          change ((siteDist _ _ : ℕ) : ℝ) ≤ _
          exact_mod_cast siteDist_le_diameter' (blockLabel g ∘
            fun i : Fin (q :: l).length => ((q :: l).get i).1) i i'
        · refine mul_nonneg hCD.le (add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => ?_))
          exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
      rw [hj, Real.norm_eq_abs]
      refine (hbd _ rfl).trans (le_of_eq ?_)
      ring
    set e := Real.exp (-ρD * euclidDiameter (Js.map site ++ (Cs.map Prod.fst).map g.index)) with he
    have he0 : 0 ≤ CD * e := mul_nonneg hCD.le (Real.exp_nonneg _)
    have hbound : eLpNorm (euclidJet W Js Cs θ0) 12 μ ≤
        ENNReal.ofReal (A Js (Cs.map Prod.fst)) := by
      refine (eLpNorm_mono_real (g := (CD * e) • S (blockLabel g q.1)) hmeas hpt).trans ?_
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg he0]
      refine (mul_le_mul' le_rfl (hSnorm _)).trans ?_
      rw [← ENNReal.ofReal_mul he0]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      change CD * e * (1 + ((L+1 : ℕ) : ℝ)^2 * S1 * Km) = Kc * e
      rw [hKc]
      ring
    exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩
  -- the derivative in basis directions
  have hbasis : ∀ cs : Fin k → Fin (d+1),
      |jet (D.logIntegral V0 E0 none) V0 J (fun i => EuclideanSpace.single (cs i) 1)| ≤
        T * Real.exp (-(r/24) * diameter J) := by
    intro cs
    set label : Fin k → g.Y × Fin (d+1) := fun i => (J i, cs i) with hlabel
    have hder := hpartial k label
    change euclidParamPartial (fun θ => euclidFreeEnergy D.b (W θ)) (List.ofFn label) θ0 =
      jet (D.logIntegral V0 E0 none) V0 J (fun i => EuclideanSpace.single (cs i) 1) at hder
    rw [← hder]
    have hdiam : (diameter J : ℝ) ≤ euclidDiameter ((List.ofFn label).map site) := by
      have h : diameter J ≤ ⌊euclidDiameter ((List.ofFn label).map site)⌋₊ := by
        refine ciSup_le' fun x => ciSup_le' fun y => Nat.le_floor ?_
        have hmem : ∀ i, J i ∈ (List.ofFn label).map site := fun i =>
          List.mem_map.mpr ⟨label i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
        exact dist_le_euclidDiameter (hmem x) (hmem y)
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le (euclidDiameter_nonneg' _))
    -- the bare mean
    have hmean : |∫ z, euclidJet W (List.ofFn label) [] θ0 z ∂μ| ≤
        Kc * Real.exp (-(r/24) * diameter J) := by
      have h := hjet (List.ofFn label) [] (by simpa using hk1) (by simpa using hk6)
      have h1 : eLpNorm (euclidJet W (List.ofFn label) [] θ0) 1 μ ≤
          ENNReal.ofReal (A (List.ofFn label) []) :=
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans h.2
      have h2 : ‖∫ z, euclidJet W (List.ofFn label) [] θ0 z ∂μ‖ ≤
          A (List.ofFn label) [] := by
        have hmeas : AEStronglyMeasurable (euclidJet W (List.ofFn label) [] θ0) μ :=
          (EuclidFamilyJets.proof d U W hfam.1 θ0 hU _ []).1.continuous.aestronglyMeasurable
        have h3 := (enorm_integral_le_lintegral_enorm
          (μ := μ) (euclidJet W (List.ofFn label) [] θ0)).trans
          ((eLpNorm_one_eq_lintegral_enorm hmeas).symm.le.trans h1)
        rw [← ofReal_norm] at h3
        exact (ENNReal.ofReal_le_ofReal_iff (hA0 _ _)).mp h3
      rw [← Real.norm_eq_abs]
      refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKc0.le)
      have h4 : r/24 ≤ ρD := by
        have := min_le_left ρD r0
        rw [← hr] at this
        linarith
      rw [List.map_nil, List.append_nil]
      have h5 := mul_le_mul h4 hdiam (Nat.cast_nonneg _) hρD.le
      rw [neg_mul, neg_mul]
      exact neg_le_neg h5
    rcases (by omega : k = 1 ∨ 2 ≤ k) with hk | hk
    · subst hk
      have h := (EuclidLogDerivative.proof d γF D.b U W hbpos hfam).2 θ0 hU (label 0)
      have he : List.ofFn label = [label 0] := by simp [List.ofFn_succ]
      rw [he] at hmean ⊢
      change |Bg.coordDeriv (label 0) (fun θ => euclidFreeEnergy D.b (W θ)) θ0| ≤ _
      rw [h]
      refine hmean.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      rw [hT]
      linarith
    · obtain ⟨H, hH, hHb, hHs⟩ := hrange
      have haI : 0 < cI / (L : ℝ) := by positivity
      have hEr : EuclidRange (W θ0) H (cI / L) CI := by
        refine ⟨haI, hCI.le, hH, fun z x y v w => ?_, fun x => ?_⟩
        · rw [hW0]
          exact hHb z x y (WithLp.toLp 2 v) (WithLp.toLp 2 w)
        · refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) (hHs x)
          change (siteDist x y : ℝ)^2 * Real.exp (cI / L * siteDist x y) * H x y = _
          rw [hgL, div_mul_eq_mul_div]
          ring
      have hEJ : EuclidJetBound D.b W θ0 k (2 * ((k : ℕ) : ℝ≥0)) A := by
        refine ⟨hA0, fun J1 J2 C1 C2 hJ hC => ?_, fun Js Cs h1 h2 => ?_⟩
        · simp only [hA]
          rw [euclidDiameter_perm ((hJ.map site).append (hC.map g.index))]
        · have h := hjet Js Cs h1 (h2.trans hk6)
          have hp : ((2 * ((k : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ 12 := by
            have : (2 * ((k : ℕ) : ℝ≥0) : ℝ≥0) ≤ 12 := by
              have h6' : ((k : ℕ) : ℝ≥0) ≤ 6 := by exact_mod_cast hk6
              calc 2 * ((k : ℕ) : ℝ≥0) ≤ 2 * 6 := mul_le_mul' le_rfl h6'
                _ = 12 := by norm_num
            exact_mod_cast this
          refine ⟨h.1.mono_exponent hp, ?_⟩
          unfold euclidLp
          refine ENNReal.toReal_le_of_le_ofReal (hA0 _ _) ?_
          exact (eLpNorm_le_eLpNorm_of_exponent_le hp).trans h.2
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have htree := EuclidLogTree.proof d γF (cI / L) CI D.b U W hbpos hfam θ0 hU H hEr n
        label A hEJ
      have hrate : euclidRate γF (cI / L) CI = r0 / L := by
        unfold euclidRate
        have h1 : Real.sqrt (γF / (2 * (CI + 1))) = Real.sqrt (cF / (2 * (CI + 1))) / L := by
          rw [hγF, show cF / (L : ℝ)^2 / (2 * (CI + 1)) = cF / (2 * (CI + 1)) / (L : ℝ)^2 by
            ring, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL0.le]
        rw [h1, min_div_div_right hL0.le, ← hr0]
      have hrr : min ρD (euclidRate γF (cI / L) CI / (g.L : ℝ)⁻¹) = r := by
        rw [hrate, hgL, div_inv_eq_mul, div_mul_cancel₀ _ hL0.ne']
      have hρk : r/24 ≤ r / (4 * ((n+1 : ℕ) : ℝ)) := by
        refine div_le_div_of_nonneg_left hrpos.le (by positivity) ?_
        have h6' : ((n+1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hk6
        linarith
      have hmass : ∀ x : g.Y, ∑ y : g.X,
          Real.exp (-(r / (4 * ((n+1 : ℕ) : ℝ))) * dist x (g.index y)) ≤ Q := by
        intro x
        have h1 : ∀ y : g.X, Real.exp (-(r / (4 * ((n+1 : ℕ) : ℝ))) * dist x (g.index y)) ≤
            Real.exp (-(r/24) * siteDist (g.index y) x) := by
          intro y
          refine Real.exp_le_exp.mpr ?_
          change -(r / (4 * ((n+1 : ℕ) : ℝ))) * (siteDist x (g.index y) : ℝ) ≤ _
          rw [Bg.PathGeometry.dist_comm x]
          exact mul_le_mul_of_nonneg_right (neg_le_neg hρk) (Nat.cast_nonneg _)
        exact (Finset.sum_le_sum fun y _ => h1 y).trans
          ((hcard (r/24) (by positivity) x).trans (le_max_right _ _))
      have hmaj := majorant_bound (d := d) (g := g) (γ := γF) (a := cI / L) (M := CI) (η := ρD)
        (Q := Q) (Kc := Kc) (m := n+1) hgl hk hγ0 haI hCI.le hρD (le_max_left _ _) hKc0.le
        site label A (by rw [hrr]; exact hrpos) hA0 (fun _ _ => le_rfl) (by
          intro x
          rw [hrr]
          exact hmass x)
      rw [hrr] at hmaj
      change euclidTreeMajorant d label (euclidKernel γF (cI / L) CI) A ≤
        N (n+1) * Real.exp (-(r / (4 * ((n+1 : ℕ) : ℝ))) *
          euclidDiameter ((List.ofFn label).map site)) at hmaj
      have hmaj' : euclidTreeMajorant d label (euclidKernel γF (cI / L) CI) A ≤
          N (n+1) * Real.exp (-(r/24) * diameter J) := by
        refine hmaj.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hN0 _))
        rw [neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul hρk hdiam (Nat.cast_nonneg _) (by positivity))
      have hNT : N (n+1) ≤ ∑ k ∈ Finset.range 7, N k :=
        Finset.single_le_sum (fun i _ => hN0 i) (Finset.mem_range.mpr (by omega))
      have h1 := (htree.trans hmaj').trans
        (mul_le_mul_of_nonneg_right hNT (Real.exp_nonneg _))
      have h2 := abs_sub_abs_le_abs_sub (euclidParamPartial
        (fun θ => euclidFreeEnergy D.b (W θ)) (List.ofFn label) θ0)
        (∫ z, euclidJet W (List.ofFn label) [] θ0 z ∂μ)
      rw [hT, add_mul]
      rw [← hμ] at h1
      linarith
  have h := abs_jet_le_basis (D.logIntegral V0 E0 none) V0 J hbasis v hv1
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d+1)) hk6)
    (mul_nonneg hT0.le (Real.exp_nonneg _))

end SigmaModel.RegularJetEstimate
