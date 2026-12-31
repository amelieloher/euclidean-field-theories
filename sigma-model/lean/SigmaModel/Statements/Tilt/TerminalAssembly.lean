module

public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Statements.Tilt.Recovery
public import SigmaModel.Statements.Tilt.Windows
public import SigmaModel.Statements.Cal.Entropy
public import SigmaModel.Statements.Cal.Sampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-!
# t.tilt.local, Step 7, assembly (P2:L5759–5764)
`TiltTerminalSpin` follows from `TiltSpinRecovery` at a fixed large depth `j`, one noisy
forward step (`CalEntropyChordTransfer`), the remaining forward steps and the last cutoff
(`CalEntropyTransfer`), the geometry of the windows (`TiltWindowTower`) and the measurability
of the sampled output (`CalSamplingLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter SigmaModel.Tilt SigmaModel.Compact
open SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal Topology

namespace SigmaModel.Tilt.TerminalAsm

theorem tv_ne_top {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : Bg.tv μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top μ Set.univ, measure_ne_top ν Set.univ⟩) ?_
  refine iSup₂_le fun A _ => add_le_add ?_ ?_
  · exact tsub_le_self.trans (measure_mono (Set.subset_univ A))
  · exact tsub_le_self.trans (measure_mono (Set.subset_univ A))

theorem tv_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ ν : Measure X)
    {g : X → Y} (hg : Measurable g) : Bg.tv (μ.map g) (ν.map g) ≤ Bg.tv μ ν := by
  refine iSup₂_le fun A hA => ?_
  rw [Measure.map_apply hg hA, Measure.map_apply hg hA]
  exact le_iSup₂_of_le (g ⁻¹' A) (hg hA) le_rfl

/-- Forgetting a trivial retained field. -/
theorem tv_unit {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → X} (hf : Measurable f) :
    (Bg.tv (μ.map fun z => ((), f z)) (ν.map fun z => ((), f z))).toReal =
      (Bg.tv (μ.map f) (ν.map f)).toReal := by
  have h : Measurable fun z => ((), f z) := measurable_const.prodMk hf
  congr 1
  apply le_antisymm
  · have := tv_map_le (μ.map f) (ν.map f) (g := fun x => ((), x))
      (measurable_const.prodMk measurable_id)
    rwa [Measure.map_map (by fun_prop) hf, Measure.map_map (by fun_prop) hf] at this
  · have := tv_map_le (μ.map fun z => ((), f z)) (ν.map fun z => ((), f z))
      (g := Prod.snd) measurable_snd
    rwa [Measure.map_map measurable_snd h, Measure.map_map measurable_snd h] at this

/-- A radius with exponentially small error. -/
theorem exists_radius (C c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ r : ℕ, 1 ≤ r ∧ C * Real.exp (-c*r) ≤ η := by
  have h : Tendsto (fun x : ℝ => C * Real.exp (-c*x)) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    simpa [Real.rpow_zero] using this.const_mul C
  have h' : Tendsto (fun r : ℕ => C * Real.exp (-c*r)) atTop (𝓝 0) :=
    h.comp tendsto_natCast_atTop_atTop
  obtain ⟨r, h1, h2⟩ := ((eventually_ge_atTop 1).and (h'.eventually (ge_mem_nhds hη))).exists
  exact ⟨r, h1, h2⟩

theorem exists_entropy (Cs η : ℝ) (hCs : 0 < Cs) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ Real.sqrt (Cs*ε) ≤ η := by
  refine ⟨η^2/Cs, by positivity, ?_⟩
  rw [mul_div_cancel₀ _ hCs.ne', Real.sqrt_sq hη.le]

theorem sqrt_bound (Cs K ε h : ℝ) (m : ℕ) (hm : 0 < m) (hmh : (m:ℝ) ≤ h^2) (hCs : 0 ≤ Cs)
    (hε : 0 ≤ ε) (hK : K ≤ ε*h^2) :
    (m:ℝ) * Real.sqrt (Cs*K/m) ≤ h^2 * Real.sqrt (Cs*ε) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (m:ℝ) * Real.sqrt (Cs*K/m) = Real.sqrt (Cs*K*m) := by
    have : Cs*K*m = (Cs*K/m) * (m:ℝ)^2 := by field_simp
    rw [this, mul_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hm'.le]
  have h2 : h^2 * Real.sqrt (Cs*ε) = Real.sqrt (Cs*ε*(h^2)^2) := by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), mul_comm]
  rw [h1, h2]
  apply Real.sqrt_le_sqrt
  have h3 : K*m ≤ (ε*h^2)*h^2 :=
    (mul_le_mul_of_nonneg_right hK hm'.le).trans
      (mul_le_mul_of_nonneg_left hmh (by positivity))
  calc Cs*K*m = Cs*(K*m) := by ring
    _ ≤ Cs*((ε*h^2)*h^2) := mul_le_mul_of_nonneg_left h3 hCs
    _ = _ := by ring

theorem card_square_le {R : ℕ} (o : Site R R) (h : ℕ) : (square o h).card ≤ h^2 := by
  refine Finset.card_image_le.trans ?_
  simp [sq]

section kernels
variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  (E : Reference D true)

theorem measurable_runv (i : Fin (s.J+1)) : Measurable (Run.v (ref := true) (s := s) i) := by
  unfold Run.v; fun_prop

theorem markov_forward (hE : E.Valid r) (i : Fin s.J) :
    let tr := Transition.forward (s := s) i
    let inp := fun z : Run s true => (tr.input E z, ())
    let K := (tr.kernel E).comap (Prod.fst : _ × Unit → _) measurable_fst
    E.P.map (fun z => (inp z, tr.result E z)) = (E.P.map inp) ⊗ₘ K := by
  intro tr inp K
  obtain ⟨hP, _, _, _, _, _, hG, _⟩ := hE.2.2.2.1
  have hGi := hG i.castSucc
  have hlaw := hE.2.2.2.2.2.1.2.2.1 i.castSucc
  have hv := measurable_runv (s := s) i.castSucc
  have hv' := measurable_runv (s := s) i.succ
  have hK : IsMarkovKernel K := by
    have : IsMarkovKernel (tr.kernel E) := by
      change IsMarkovKernel ((E.givenV i.castSucc).map (Run.v i.succ))
      exact Kernel.IsMarkovKernel.map _ hv'
    infer_instance
  have hinp : Measurable inp := hv.prodMk measurable_const
  have hres : Measurable (tr.result E) := hv'
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (hinp.prodMk hres), Measure.lintegral_compProd hf,
    lintegral_map hf.lintegral_kernel_prod_right' hinp]
  have h1 := congrArg (fun κ => ∫⁻ p, f ((p.1, ()), p.2.v i.succ) ∂κ) hlaw
  have hF : Measurable fun p : Level s true i.castSucc × Run s true =>
      f ((p.1, ()), p.2.v i.succ) :=
    hf.comp ((measurable_fst.prodMk measurable_const).prodMk (hv'.comp measurable_snd))
  rw [lintegral_map hF (hv.prodMk measurable_id'), Measure.lintegral_compProd hF,
    lintegral_map (hF.lintegral_kernel_prod_right') hv] at h1
  refine h1.trans (lintegral_congr fun z => ?_)
  have h2 : K (inp z) = (E.givenV i.castSucc (z.v i.castSucc)).map (Run.v i.succ) := by
    change (Kernel.map (E.givenV i.castSucc) (Run.v i.succ)) (z.v i.castSucc) = _
    exact Kernel.map_apply _ hv' _
  rw [h2]
  refine Eq.trans ?_ (lintegral_map (hf.comp measurable_prodMk_left) hv').symm
  rfl

theorem markov_terminal (hE : E.Valid r)
    (hF : Measurable (Cal.output (K := s.mesh) E.samplers :
      VArray s true (Fin.last s.J) → Level s true (Fin.last s.J))) :
    let tr := Transition.terminal (s := s) false
    let inp := fun z : Run s true => (tr.input E z, ())
    let K := (tr.kernel E).comap (Prod.fst : _ × Unit → _) measurable_fst
    E.P.map (fun z => (inp z, tr.result E z)) = (E.P.map inp) ⊗ₘ K := by
  intro tr inp K
  obtain ⟨hP, _, _, _, _, hO, _, _⟩ := hE.2.2.2.1
  have hOl := hO (Fin.last s.J)
  have hobs : ∀ i, IsMarkovKernel (E.observe i) := hO
  have hdraw := hE.2.2.2.2.2.1.2.2.2.2.2.2.1
  have hP' := hE.2.2.2.2.2.1.2.2.2.2.2.2.2
  have hv := measurable_runv (s := s) (Fin.last s.J)
  have hK : IsMarkovKernel K := by
    have : IsMarkovKernel (tr.kernel E) := by
      change IsMarkovKernel ((E.observe (Fin.last s.J)).map (Cal.output (K := s.mesh) E.samplers))
      exact Kernel.IsMarkovKernel.map _ hF
    infer_instance
  have hinp : Measurable inp := hv.prodMk measurable_const
  have hres : Measurable (tr.result E) := by
    have : Measurable (Run.ω (s := s) (ref := true)) := by unfold Run.ω; fun_prop
    exact hF.comp this
  obtain ⟨_, _, _, _, _, _, _, _, _, hJ⟩ := hE.2.2.2.1
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (hinp.prodMk hres), Measure.lintegral_compProd hf,
    lintegral_map hf.lintegral_kernel_prod_right' hinp]
  have hcore : Measurable fun c : Core s true => c.2 (Fin.last s.J) := by fun_prop
  let G : Level s true (Fin.last s.J) → ℝ≥0∞ := fun w =>
    ∫⁻ om, f ((w, ()), Cal.output (K := s.mesh) E.samplers om) ∂E.observe (Fin.last s.J) w
  have hf2 : Measurable fun p : Level s true (Fin.last s.J) × VArray s true (Fin.last s.J) =>
      f ((p.1, ()), Cal.output (K := s.mesh) E.samplers p.2) :=
    hf.comp ((measurable_fst.prodMk measurable_const).prodMk (hF.comp measurable_snd))
  have hG : Measurable G := hf2.lintegral_kernel_prod_right'
  have hKG : ∀ z, (∫⁻ b, f (inp z, b) ∂K (inp z)) = G (z.v (Fin.last s.J)) := by
    intro z
    change (∫⁻ b, f ((z.v (Fin.last s.J), ()), b) ∂(Kernel.map (E.observe (Fin.last s.J))
      (Cal.output (K := s.mesh) E.samplers)) (z.v (Fin.last s.J))) = _
    rw [Kernel.map_apply _ hF]
    exact lintegral_map (hf.comp measurable_prodMk_left) hF
  have hint : Measurable fun z : Run s true =>
      f ((z.v (Fin.last s.J), ()), Cal.output (K := s.mesh) E.samplers z.ω) :=
    hf.comp (hinp.prodMk hres)
  have key : ∀ (g : Run s true → ℝ≥0∞), Measurable g →
      ∫⁻ z, g z ∂E.P = ∫⁻ c, ∫⁻ d, g (c, d) ∂E.jointDraws c ∂(E.P.map Prod.fst) := by
    intro g hg
    conv_lhs => rw [hP']
    exact Measure.lintegral_compProd hg
  change ∫⁻ z, f ((z.v (Fin.last s.J), ()), Cal.output (K := s.mesh) E.samplers z.ω) ∂E.P =
    ∫⁻ z, ∫⁻ b, f (inp z, b) ∂K (inp z) ∂E.P
  simp_rw [hKG]
  rw [key _ hint, key _ (by exact hG.comp hv)]
  refine lintegral_congr fun c => ?_
  have hsm : IsMarkovKernel E.jointDraws := hJ
  change (∫⁻ d, f ((c.2 (Fin.last s.J), ()), Cal.output (K := s.mesh) E.samplers d.1)
      ∂E.jointDraws c) = ∫⁻ _, G (c.2 (Fin.last s.J)) ∂E.jointDraws c
  rw [lintegral_const, measure_univ, mul_one, hdraw c]
  have hpi : IsProbabilityMeasure (Measure.pi fun i => E.observe i (c.2 i)) := by
    have : ∀ i, IsProbabilityMeasure (E.observe i (c.2 i)) := fun i => by
      have := hobs i; infer_instance
    infer_instance
  have hol : IsProbabilityMeasure (E.observe (Fin.last s.J) (c.2 (Fin.last s.J))) := by
    infer_instance
  have hm : Measurable fun d : Draws s true =>
      f ((c.2 (Fin.last s.J), ()), Cal.output (K := s.mesh) E.samplers d.1) :=
    hf.comp (measurable_const.prodMk (hF.comp measurable_fst))
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rfl

end kernels

/-- The finite set of offsets from `L^j x` which the fine windows use. -/
theorem exists_offsets (N : ℕ) : ∃ A : Finset (Site 0 0), A.Nonempty ∧
    ∀ a : Site 0 0, a.1.valMinAbs.natAbs ≤ N → a.2.valMinAbs.natAbs ≤ N → a ∈ A := by
  let I : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let A : Finset (ℤ × ℤ) := I ×ˢ I
  have hmem : ∀ z : ℤ × ℤ, z.1.natAbs ≤ N → z.2.natAbs ≤ N → z ∈ A := by
    intro z h1 h2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ A := hmem _ (by simp) (by simp)
  exact ⟨(A : Finset (Site 0 0)), ⟨_, h0⟩, fun a h1 h2 => hmem a h1 h2⟩

/-- The sum of the variations of the fields at level `i` in the windows `V`. -/
noncomputable def winTV {s : Schedule} (P T : Measure (Run s true)) (i : Fin (s.J+1)) {m : ℕ}
    (V : Fin m → Finset (s.LevelSite true i)) : ℝ :=
  ∑ a, (Bg.tv (T.map fun z => restrictField (V a) (z.v i))
    (P.map fun z => restrictField (V a) (z.v i))).toReal

theorem measurable_window {s : Schedule} (i : Fin (s.J+1)) (A : Finset (s.LevelSite true i)) :
    Measurable fun z : Run s true => restrictField A (z.v i) :=
  (by unfold restrictField; fun_prop : Measurable (restrictField (X := Sph s.n) A)).comp
    (measurable_runv _)

theorem winTV_unit {s : Schedule} (P T : Measure (Run s true)) [IsFiniteMeasure P]
    [IsFiniteMeasure T] (i : Fin (s.J+1)) {m : ℕ} (V : Fin m → Finset (s.LevelSite true i)) :
    (∑ a, (Bg.tv (T.map fun z => ((), restrictField (V a) (z.v i)))
      (P.map fun z => ((), restrictField (V a) (z.v i)))).toReal) = winTV P T i V :=
  Finset.sum_congr rfl fun a _ => tv_unit T P (measurable_window i (V a))

/-- The arithmetic of one transfer step: the normalised estimate becomes a bound for the
unnormalised sums with an error `2 η h²`. -/
theorem step_arith (A B C c Cs CsM η ε₁ h K : ℝ) (radius m : ℕ) (hm : 0 < m)
    (hmh : (m:ℝ) ≤ h^2) (he : C * Real.exp (-c*radius) ≤ η) (hη : 0 < η) (hCs : 0 ≤ Cs)
    (hle : Cs ≤ CsM) (hε : 0 ≤ ε₁) (hsq : Real.sqrt (CsM*ε₁) ≤ η) (hK : K ≤ ε₁*h^2)
    (hyp : A / m ≤ B / m + C * Real.exp (-c*radius) + Real.sqrt (Cs*K/m)) :
    A ≤ B + h^2 * (2*η) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h0 := (div_le_iff₀ hm').mp hyp
  have h1 := mul_le_mul_of_nonneg_left he hm'.le
  have h2 := sqrt_bound Cs _ ε₁ h m hm hmh hCs hε hK
  have h3 : Real.sqrt (Cs*ε₁) ≤ η :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle hε)).trans hsq
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg h)
  have h5 := mul_le_mul_of_nonneg_right hmh hη.le
  have e : (B / m + C * Real.exp (-c*radius) + Real.sqrt (Cs*K/m)) * m =
      B + m * (C * Real.exp (-c*radius)) + m * Real.sqrt (Cs*K/m) := by
    field_simp
  rw [e] at h0
  linarith

theorem sum_integral_le {G : Type*} {m : ℕ} (xG : Fin m → G) (hxG : Function.Injective xG)
    (Gs : Finset G) (hmem : ∀ a, xG a ∈ Gs) (f : G → ℝ≥0∞) (δ h : ℝ) (hδ : 0 ≤ δ)
    (hne : Gs.card ≠ 0) (hcard : (Gs.card : ℝ) ≤ h^2)
    (hcost : (∑ y ∈ Gs, f y) / (Gs.card : ℝ≥0∞) ≤ ENNReal.ofReal δ) :
    ∑ a, f (xG a) ≤ ENNReal.ofReal (δ * h^2) := by
  classical
  have h1 : ∑ a, f (xG a) ≤ ∑ y ∈ Gs, f y := by
    rw [← Finset.sum_image (f := f) (g := xG) (s := Finset.univ) (fun a _ b _ h => hxG h)]
    refine Finset.sum_le_sum_of_subset fun y hy => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact hmem a
  have h2 := (ENNReal.div_le_iff (by exact_mod_cast hne) (by simp)).mp hcost
  refine h1.trans (h2.trans ?_)
  rw [ENNReal.ofReal_mul hδ]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

/-- One coupling of the fine window, read off a coupling of the spin windows. -/
theorem window_coupling {s : Schedule} (j : ℕ) (hj : j ≤ s.J) (k : Fin (s.J+1))
    (hk : levelAt s j hj = k) (Aset : Finset (Site 0 0))
    (x : s.LevelSite true (Fin.last s.J)) (V : Finset (s.LevelSite true k))
    (off : V → Aset) (hoff : ∀ z, z.val = placed s.L j x (off z).val)
    (P T : Measure (Run s true)) [IsProbabilityMeasure T]
    (π : Measure (Config Aset s.n × Config Aset s.n))
    (hπ : Bg.IsCoupling (T.map (spinWindow j hj Aset x)) (P.map (spinWindow j hj Aset x)) π) :
    ∃ πa : Measure (Config V s.n × Config V s.n),
      (IsProbabilityMeasure πa ∧
        πa.map Prod.fst = T.map (fun z => restrictField V (z.v k)) ∧
        πa.map Prod.snd = P.map (fun z => restrictField V (z.v k))) ∧
      ∫ z, ⨆ w : V, ‖(z.1 w : Amb s.n)-(z.2 w : Amb s.n)‖ ∂πa ≤
        (∫⁻ z, edist z.1 z.2 ∂π).toReal ∧
      ∫⁻ z, edist z.1 z.2 ∂π ≠ ∞ := by
  subst hk
  have hsw : Measurable (spinWindow j (hj : j ≤ s.J) Aset x) := by
    refine Measurable.of_eval fun b => ?_
    unfold spinWindow Run.v
    fun_prop
  have hp : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have := congrArg (fun μ => μ Set.univ) hπ.1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply hsw MeasurableSet.univ] at this
    simpa using this
  let g := fun (w : Config Aset s.n) (z : V) => w (off z)
  have hg : Measurable g := Measurable.of_eval fun z => measurable_pi_apply _
  have hgg : Measurable (Prod.map g g) := hg.prodMap hg
  have hsw_eq : g ∘ spinWindow j hj Aset x =
      fun z : Run s true => restrictField V (z.v (levelAt s j hj)) := by
    funext z w
    unfold restrictField
    rw [hoff w]
    rfl
  have hbd : ∀ z : Config Aset s.n × Config Aset s.n, edist z.1 z.2 ≤ 2 := by
    intro z
    rw [edist_dist]
    refine (ENNReal.ofReal_le_ofReal (?_ : dist z.1 z.2 ≤ 2)).trans (by simp)
    refine (dist_pi_le_iff zero_le_two).mpr fun b => ?_
    change dist (z.1 b : Amb s.n) (z.2 b : Amb s.n) ≤ 2
    refine (dist_le_norm_add_norm _ _).trans ?_
    simp [one_add_one_eq_two]
  have hfin : (∫⁻ z, edist z.1 z.2 ∂π) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofNat_ne_top
      ((lintegral_mono hbd).trans ?_ : _ ≤ (2:ℝ≥0∞))
    simp
  refine ⟨π.map (Prod.map g g), ⟨⟨by rw [Measure.map_apply hgg MeasurableSet.univ]; simp⟩,
    ?_, ?_⟩, ?_, hfin⟩
  · rw [Measure.map_map measurable_fst hgg,
      show Prod.fst ∘ Prod.map g g = g ∘ Prod.fst from rfl,
      ← Measure.map_map hg measurable_fst, hπ.1, Measure.map_map hg hsw, hsw_eq]
  · rw [Measure.map_map measurable_snd hgg,
      show Prod.snd ∘ Prod.map g g = g ∘ Prod.snd from rfl,
      ← Measure.map_map hg measurable_snd, hπ.2, Measure.map_map hg hsw, hsw_eq]
  · set f := fun z : Config V s.n × Config V s.n =>
      ⨆ w, ‖(z.1 w : Amb s.n)-(z.2 w : Amb s.n)‖ with hf
    have hfm : Measurable f := by
      refine Measurable.iSup fun w => ?_
      fun_prop
    have hf0 : ∀ z, 0 ≤ f z := fun z => Real.iSup_nonneg fun _ => norm_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfm.aestronglyMeasurable]
    refine ENNReal.toReal_mono hfin ?_
    rw [lintegral_map hfm.ennreal_ofReal hgg]
    refine lintegral_mono fun z => ?_
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    refine Real.iSup_le (fun w => ?_) dist_nonneg
    have := dist_le_pi_dist z.1 z.2 (off w)
    rwa [Subtype.dist_eq, dist_eq_norm] at this

/-- The conclusion of `CalEntropyTransfer` for one choice of the window data and constants. -/
def FwdBound (r : Cal.Rules) (H : ℝ) (j diam mult rad : ℕ) (C c Cs : ℝ) : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
        ∀ E : Reference D true, E.Valid r →
        ∀ tr : Transition s, depth tr.source ≤ j → depth tr.target ≤ j →
        ∀ m : ℕ, 0 < m → ∀ A : Fin m → Finset (s.LevelSite true tr.target),
          tr.windowsValid true A diam mult →
        ∀ (Z : Type) [MeasurableSpace Z] (aux : Run s true → Z), Measurable aux →
        let inp := fun z => (tr.input E z, aux z)
        let K := (tr.kernel E).comap Prod.fst measurable_fst
        E.P.map (fun z => (inp z,tr.result E z)) = (E.P.map inp) ⊗ₘ K →
        ∀ (Y : Fin m → Type) [∀ a, MeasurableSpace (Y a)]
          (keep : ∀ a, Z → Y a), (∀ a, Measurable (keep a)) →
        ∀ T S : Measure (Run s true), IsProbabilityMeasure T → IsProbabilityMeasure S →
          T ≪ E.P → S ≪ E.P → klDiv T E.P ≠ ∞ → klDiv S E.P ≠ ∞ →
        let input := fun a z =>
          (keep a (aux z), restrictField (tr.inputWindow hs true (A a) (2*rad))
            (tr.input E z))
        let output := fun a z => (keep a (aux z), restrictField (A a) (tr.result E z))
        (∑ a : Fin m, (Bg.tv (T.map (output a)) (S.map (output a))).toReal) / m ≤
          (∑ a : Fin m, (Bg.tv (T.map (input a)) (S.map (input a))).toReal) / m +
            C * Real.exp (-c*rad) +
            Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m)

/-- The conclusion of `CalEntropyChordTransfer` for one choice of the data and constants. -/
def ChordBound (r : Cal.Rules) (H : ℝ) (j diam mult rad : ℕ) (C c Cs : ℝ) : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
        ∀ E : Reference D true, E.Valid r →
        ∀ i : Fin s.J, depth i.castSucc ≤ j →
        let tr := Transition.forward i
        ∀ m : ℕ, 0 < m → ∀ A : Fin m → Finset (s.LevelSite true i.succ),
          tr.windowsValid true A (diam) mult →
        ∀ T S : Measure (Run s true), IsProbabilityMeasure T → IsProbabilityMeasure S →
          T ≪ E.P → S ≪ E.P → klDiv T E.P ≠ ∞ → klDiv S E.P ≠ ∞ →
        let B := fun a => tr.inputWindow hs true (A a) (2*rad)
        let input := fun a z => restrictField (B a) (z.v i.castSucc)
        let out := fun a z => restrictField (A a) (z.v i.succ)
        ∀ π : ∀ a : Fin m, Measure (Config (B a) s.n × Config (B a) s.n),
          (∀ a, IsProbabilityMeasure (π a) ∧
            (π a).map Prod.fst = T.map (input a) ∧ (π a).map Prod.snd = S.map (input a)) →
        (∑ a : Fin m, (Bg.tv (T.map (out a)) (S.map (out a))).toReal) / m ≤
          Cs * (∑ a : Fin m, ∫ z, ⨆ x : B a, ‖(z.1 x : Amb s.n)-(z.2 x : Amb s.n)‖
            ∂π a) / m + C*Real.exp (-c*rad) +
            Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m)

section steps
variable {r : Cal.Rules} {H : ℝ} {j diam mult rad : ℕ} {C c Cs CsM η ε₁ : ℝ}
  {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}
  {T : Measure (Run s true)} {h m : ℕ}

/-- The data of one tilted law at one period. -/
structure Tilted (E : Reference D true) (T : Measure (Run s true)) (ε₁ : ℝ) (h : ℕ) : Prop where
  prob : IsProbabilityMeasure T
  ac : T ≪ E.P
  fin : klDiv T E.P ≠ ∞
  entropy : (klDiv T E.P).toReal + (klDiv E.P E.P).toReal ≤ ε₁ * (h:ℝ)^2

theorem forward_step (hb : FwdBound r H j diam mult rad C c Cs) (hsH : s.H = H)
    (hE : E.Valid r) (hT : Tilted E T ε₁ h) (hm : 0 < m) (hmh : (m:ℝ) ≤ (h:ℝ)^2)
    (he : C * Real.exp (-c*rad) ≤ η) (hη : 0 < η) (hCs : 0 ≤ Cs) (hle : Cs ≤ CsM)
    (hε : 0 ≤ ε₁) (hsq : Real.sqrt (CsM*ε₁) ≤ η) (i : Fin s.J) (hsrc : s.J - i.val ≤ j)
    (V : Fin m → Finset (s.LevelSite true i.succ))
    (hV : (Transition.forward i).windowsValid true V diam mult) :
    winTV E.P T i.succ V ≤
      winTV E.P T i.castSucc
        (fun a => (Transition.forward i).inputWindow hs true (V a) (2*rad)) +
      (h:ℝ)^2 * (2*η) := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have := hT.prob
  have h' := hb s hs D hsH E hE (Transition.forward i) hsrc
    (by change s.J - (i.val+1) ≤ j; omega) m hm V hV
    Unit (fun _ => ()) measurable_const (markov_forward E hE i) (fun _ => Unit)
    (fun _ _ => ()) (fun _ => measurable_const) T E.P hT.prob hP hT.ac
    Measure.AbsolutelyContinuous.rfl hT.fin (by rw [klDiv_self]; exact ENNReal.zero_ne_top)
  have h'' := step_arith _ _ C c Cs CsM η ε₁ h _ rad m hm hmh he hη hCs hle hε hsq hT.entropy h'
  have h3 : (∑ a, (Bg.tv (T.map fun z => ((), restrictField (V a) (z.v i.succ)))
        (E.P.map fun z => ((), restrictField (V a) (z.v i.succ)))).toReal) ≤
      (∑ a, (Bg.tv
        (T.map fun z => ((), restrictField
          ((Transition.forward i).inputWindow hs true (V a) (2*rad)) (z.v i.castSucc)))
        (E.P.map fun z => ((), restrictField
          ((Transition.forward i).inputWindow hs true (V a) (2*rad)) (z.v i.castSucc)))).toReal) +
      (h:ℝ)^2 * (2*η) := h''
  refine (le_of_eq ?_).trans (h3.trans (add_le_add (le_of_eq ?_) le_rfl))
  · exact Finset.sum_congr rfl fun a _ => (tv_unit T E.P (measurable_window _ _)).symm
  · exact Finset.sum_congr rfl fun a _ => tv_unit T E.P (measurable_window _ _)

theorem cutoff_step (hb : FwdBound r H j diam mult rad C c Cs) (hsH : s.H = H)
    (hE : E.Valid r) (hT : Tilted E T ε₁ h) (hm : 0 < m) (hmh : (m:ℝ) ≤ (h:ℝ)^2)
    (he : C * Real.exp (-c*rad) ≤ η) (hη : 0 < η) (hCs : 0 ≤ Cs) (hle : Cs ≤ CsM)
    (hε : 0 ≤ ε₁) (hsq : Real.sqrt (CsM*ε₁) ≤ η)
    (hF : Measurable (Cal.output (K := s.mesh) E.samplers :
      VArray s true (Fin.last s.J) → Level s true (Fin.last s.J)))
    (V : Fin m → Finset (s.LevelSite true (Fin.last s.J)))
    (hV : (Transition.terminal (s := s) false).windowsValid true V diam mult) :
    (∑ a, (Bg.tv (T.map fun z => restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω))
      (E.P.map fun z => restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω))).toReal) ≤
      winTV E.P T (Fin.last s.J)
        (fun a => (Transition.terminal (s := s) false).inputWindow hs true (V a) (2*rad)) +
      (h:ℝ)^2 * (2*η) := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have := hT.prob
  have hFm : Measurable fun z : Run s true => Cal.output (K := s.mesh) E.samplers z.ω := by
    have : Measurable (Run.ω (s := s) (ref := true)) := by unfold Run.ω; fun_prop
    exact hF.comp this
  have hres : ∀ a, Measurable fun z : Run s true =>
      restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω) := fun a =>
    (by unfold restrictField; fun_prop : Measurable (restrictField (X := Sph s.n) (V a))).comp hFm
  have h' := hb s hs D hsH E hE (Transition.terminal false)
    (by change s.J - s.J ≤ j; omega) (by change s.J - s.J ≤ j; omega) m hm V hV
    Unit (fun _ => ()) measurable_const (markov_terminal E hE hF) (fun _ => Unit)
    (fun _ _ => ()) (fun _ => measurable_const) T E.P hT.prob hP hT.ac
    Measure.AbsolutelyContinuous.rfl hT.fin (by rw [klDiv_self]; exact ENNReal.zero_ne_top)
  have e1 : (∑ a, (Bg.tv
        (T.map fun z => ((), restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω)))
        (E.P.map fun z =>
          ((), restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω)))).toReal) =
      ∑ a, (Bg.tv
        (T.map fun z => restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω))
        (E.P.map fun z => restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω))).toReal :=
    Finset.sum_congr rfl fun a _ => tv_unit T E.P (hres a)
  have h'' := step_arith _ _ C c Cs CsM η ε₁ h _ rad m hm hmh he hη hCs hle hε hsq hT.entropy h'
  have h3 : (∑ a, (Bg.tv
        (T.map fun z => ((), restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω)))
        (E.P.map fun z =>
          ((), restrictField (V a) (Cal.output (K := s.mesh) E.samplers z.ω)))).toReal) ≤
      (∑ a, (Bg.tv
        (T.map fun z => ((), restrictField
          ((Transition.terminal (s := s) false).inputWindow hs true (V a) (2*rad))
          (z.v (Fin.last s.J))))
        (E.P.map fun z => ((), restrictField
          ((Transition.terminal (s := s) false).inputWindow hs true (V a) (2*rad))
          (z.v (Fin.last s.J))))).toReal) +
      (h:ℝ)^2 * (2*η) := h''
  refine (le_of_eq e1.symm).trans (h3.trans (add_le_add (le_of_eq ?_) le_rfl))
  exact Finset.sum_congr rfl fun a _ => tv_unit T E.P (measurable_window _ _)

theorem noisy_step (hb : ChordBound r H j diam mult rad C c Cs) (hsH : s.H = H)
    (hE : E.Valid r) (hT : Tilted E T ε₁ h) (hm : 0 < m) (hmh : (m:ℝ) ≤ (h:ℝ)^2)
    (he : C * Real.exp (-c*rad) ≤ η) (hη : 0 < η) (hCs : 0 < Cs) (hle : Cs ≤ CsM)
    (hε : 0 ≤ ε₁) (hsq : Real.sqrt (CsM*ε₁) ≤ η) (hjJ : j ≤ s.J) (i : Fin s.J)
    (hi : s.J - i.val = j) (V : Fin m → Finset (s.LevelSite true i.succ))
    (hV : (Transition.forward i).windowsValid true V diam mult)
    (Aset : Finset (Site 0 0)) (x : Fin m → s.LevelSite true (Fin.last s.J))
    (off : ∀ a, (Transition.forward i).inputWindow hs true (V a) (2*rad) → Aset)
    (hoff : ∀ a z, z.val = placed s.L j (x a) (off a z).val)
    (π : Fin m → Measure (Config Aset s.n × Config Aset s.n))
    (hπ : ∀ a, Bg.IsCoupling (T.map (spinWindow j hjJ Aset (x a)))
      (E.P.map (spinWindow j hjJ Aset (x a))) (π a))
    (hcost : (∑ a, ∫⁻ z, edist z.1 z.2 ∂π a) ≤ ENNReal.ofReal (η / Cs * (h:ℝ)^2)) :
    winTV E.P T i.succ V ≤ (h:ℝ)^2 * (2*η) + (h:ℝ)^2 * η := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have := hT.prob
  have hlev : levelAt s j hjJ = i.castSucc := by
    apply Fin.ext; change s.J - j = i.val; omega
  have hcpl := fun a => window_coupling j hjJ i.castSucc hlev Aset (x a) _ (off a) (hoff a)
    E.P T (π a) (hπ a)
  choose πa hπa hint hne using hcpl
  have h' := hb s hs D hsH E hE i (by change s.J - i.val ≤ j; omega) m hm V hV T E.P hT.prob
    hP hT.ac Measure.AbsolutelyContinuous.rfl hT.fin
    (by rw [klDiv_self]; exact ENNReal.zero_ne_top) πa hπa
  have h'' := step_arith _ _ C c Cs CsM η ε₁ h _ rad m hm hmh
    he hη hCs.le hle hε hsq hT.entropy h'
  refine le_trans h'' ?_
  rw [add_comm ((h:ℝ)^2 * (2*η))]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ η / Cs * (h:ℝ)^2) hCs.le).trans (le_of_eq ?_)
  · refine (Finset.sum_le_sum fun a _ => hint a).trans ?_
    rw [← ENNReal.toReal_sum fun a _ => hne a]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (div_nonneg hη.le hCs.le) (sq_nonneg _)) hcost
  · field_simp

end steps

/-- The radii of the tower and the radius of the windows, chosen one after the other. -/
def radiusSeq (R : ℕ → ℕ → ℕ) (ρ₀ : ℕ) : ℕ → ℕ
  | 0 => ρ₀
  | d+1 => radiusSeq R ρ₀ d +
      2 * R (2*radiusSeq R ρ₀ d) ((2*radiusSeq R ρ₀ d+1)^2)

theorem towerRadius_eq (u radT : ℕ) (R : ℕ → ℕ → ℕ) (rad : ℕ → ℕ) (k : ℕ)
    (h : ∀ d < k, rad d = R (2*radiusSeq R (u+2*radT) d) ((2*radiusSeq R (u+2*radT) d+1)^2)) :
    towerRadius u radT rad k = radiusSeq R (u+2*radT) k := by
  induction k with
  | zero => simp [towerRadius, radiusSeq]
  | succ k ih =>
    have ih := ih fun d hd => h d (by omega)
    unfold towerRadius at ih ⊢
    rw [Finset.sum_range_succ, ← add_assoc, ih, radiusSeq, h k (by omega)]

theorem telescope (a : ℕ → ℝ) (e : ℝ) (m : ℕ) (h : ∀ d < m, a d ≤ a (d+1) + e) :
    a 0 ≤ a m + m*e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun d hd => h d (by omega)
    have h2 := h m (by omega)
    push_cast
    linarith

/-- The estimate for one tilted law at one period: the last cutoff, `j-1` forward steps and
the noisy step, from a coupling of the spin windows at the anchors `x`. -/
theorem sum_estimate (hTower : TiltWindowTower.Stmt)
    {r : Cal.Rules} {H η ε₁ CsC CsM cC CC : ℝ} {j u radC m h : ℕ}
    (hj1 : 1 ≤ j) (Rad : ℕ → ℕ → ℕ) (Cf cf Csf : ℕ → ℕ → ℝ) (hη : 0 < η)
    (hCsf : ∀ d e, 0 < Csf d e)
    (herrf : ∀ d e, Cf d e * Real.exp (-(cf d e)*(Rad d e)) ≤ η)
    (hfw : ∀ d e, FwdBound r H j d e (Rad d e) (Cf d e) (cf d e) (Csf d e))
    (ρ : ℕ → ℕ) (hρ : ρ = radiusSeq Rad (u+2*Rad (2*u) ((2*u+1)^2)))
    (rad' : ℕ → ℕ)
    (hrad' : rad' = fun d => if d = j-1 then radC else Rad (2*ρ d) ((2*ρ d+1)^2))
    (hC : ChordBound r H j (2*ρ (j-1)) ((2*ρ (j-1)+1)^2) radC CC cC CsC)
    (herrC : CC * Real.exp (-cC*radC) ≤ η) (hCsC : 0 < CsC)
    (hCsM : CsM = Csf (2*u) ((2*u+1)^2) + CsC +
      ∑ d ∈ Finset.range j, Csf (2*ρ d) ((2*ρ d+1)^2))
    (hε₁ : 0 < ε₁) (hsq : Real.sqrt (CsM*ε₁) ≤ η)
    {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}
    {T : Measure (Run s true)} (hsH : s.H = H) (hE : E.Valid r) (htil : Tilted E T ε₁ h)
    (hsL : s.L = r.L) (hjJ : j ≤ s.J)
    [NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1)))]
    (hF : Measurable (Cal.output (K := s.mesh) E.samplers :
      VArray s true (Fin.last s.J) → Level s true (Fin.last s.J)))
    (hm0 : 0 < m) (hmh : (m:ℝ) ≤ (h:ℝ)^2)
    (x : Fin m → s.LevelSite true (Fin.last s.J)) (hx : Function.Injective x)
    (Aset : Finset (Site 0 0))
    (hmemA : ∀ a : Site 0 0,
      a.1.valMinAbs.natAbs ≤ r.L^j*(towerRadius u (Rad (2*u) ((2*u+1)^2)) rad' j+1) →
      a.2.valMinAbs.natAbs ≤ r.L^j*(towerRadius u (Rad (2*u) ((2*u+1)^2)) rad' j+1) → a ∈ Aset)
    (π : Fin m → Measure (Config Aset s.n × Config Aset s.n))
    (hπ : ∀ a, Bg.IsCoupling (T.map (spinWindow j hjJ Aset (x a)))
      (E.P.map (spinWindow j hjJ Aset (x a))) (π a))
    (hcost : (∑ a, ∫⁻ z, edist z.1 z.2 ∂π a) ≤ ENNReal.ofReal (η / CsC * (h:ℝ)^2)) :
    (∑ a, (Bg.tv
      (T.map fun z => restrictField
        (Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x a} u)
        (Cal.output (K := s.mesh) E.samplers z.ω))
      (E.P.map fun z => restrictField
        (Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x a} u)
        (Cal.output (K := s.mesh) E.samplers z.ω))).toReal) ≤
      (2*(j+1)+1) * η * (h:ℝ)^2 := by
  obtain ⟨radT, hradT⟩ : ∃ n, n = Rad (2*u) ((2*u+1)^2) := ⟨_, rfl⟩
  rw [← hradT] at hρ hmemA
  obtain ⟨rad, hrad⟩ : ∃ f : ℕ → ℕ, f = fun d => Rad (2*ρ d) ((2*ρ d+1)^2) := ⟨_, rfl⟩
  have hrad'2 : rad' = fun d => if d = j-1 then radC else rad d := by rw [hrad', hrad]
  clear hrad'
  have hCsT : 0 < Csf (2*u) ((2*u+1)^2) := hCsf _ _
  have hsum0 : 0 ≤ ∑ d ∈ Finset.range j, Csf (2*ρ d) ((2*ρ d+1)^2) :=
    Finset.sum_nonneg fun d _ => (hCsf _ _).le
  have htow := hTower s hs u radT rad'
  obtain ⟨hW0, hW0m, htow⟩ := htow
  have hcount : ∀ (i : Fin (s.J+1)) (Wd : s.LevelSite true (Fin.last s.J) →
      Finset (s.LevelSite true i)) (M : ℕ),
      (∀ y, (Finset.univ.filter fun z : s.LevelSite true (Fin.last s.J) =>
        y ∈ (Wd z).image (Cal.ancestor s true i (Fin.last s.J))).card ≤ M) →
      ∀ y, (Finset.univ.filter fun a : Fin m =>
        y ∈ (Wd (x a)).image (Cal.ancestor s true i (Fin.last s.J))).card ≤ M := by
    intro i Wd M hM y
    refine le_trans ?_ (hM y)
    refine Finset.card_le_card_of_injOn x (fun a ha => ?_) hx.injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact ha
  have hrad'lt : ∀ d < j, d ≠ j-1 → rad' d = rad d := fun d _ hd => by
    simp only [hrad'2, ite_eq_right hd]
  have hρd : ∀ d < j, towerRadius u radT rad' d = ρ d := by
    intro d hd
    rw [hρ]
    refine towerRadius_eq u radT Rad rad' d fun e he => ?_
    rw [hrad'lt e (by omega) (by omega), hrad, hρ]
  -- the sum of variations of the windows at depth d
  obtain ⟨Sd, hSd⟩ : ∃ f : ℕ → ℝ, f = fun d : ℕ => if hd : d ≤ s.J then
      winTV E.P T (levelAt s d hd)
        (fun a => windowTower hs u radT rad' (x a) (levelAt s d hd))
    else 0 := ⟨_, rfl⟩
  have hSdi : ∀ d, d ≤ s.J → ∀ i : Fin (s.J+1), s.J - d = i.val →
      Sd d = winTV E.P T i (fun a => windowTower hs u radT rad' (x a) i) := by
    intro d hd i hi
    obtain rfl : levelAt s d hd = i := Fin.ext hi
    rw [hSd]; exact dite_eq_left hd
  have hCsT_le : Csf (2*u) ((2*u+1)^2) ≤ CsM := by rw [hCsM]; linarith
  have hCsC_le : CsC ≤ CsM := by rw [hCsM]; linarith
  have hCsf_le : ∀ d < j, Csf (2*ρ d) ((2*ρ d+1)^2) ≤ CsM := by
    intro d hd
    have := Finset.single_le_sum (f := fun d => Csf (2*ρ d) ((2*ρ d+1)^2))
      (fun d _ => (hCsf _ _).le) (Finset.mem_range.mpr hd)
    rw [hCsM]; linarith
  -- the last cutoff
  have hlast : (∑ a, (Bg.tv
    (T.map fun z => restrictField
      (Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x a} u)
      (Cal.output (K := s.mesh) E.samplers z.ω))
    (E.P.map fun z => restrictField
      (Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x a} u)
      (Cal.output (K := s.mesh) E.samplers z.ω))).toReal) ≤
      Sd 0 + (h:ℝ)^2 * (2*η) := by
    have hvalid : (Transition.terminal (s := s) false).windowsValid true
        (fun a => Compact.neighbourhood
          (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x a} u)
        (2*u) ((2*u+1)^2) :=
      ⟨fun a => hW0 (x a), hcount (Fin.last s.J)
        (fun y => Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {y} u)
        ((2*u+1)^2) hW0m⟩
    have h' := cutoff_step (hfw (2*u) ((2*u+1)^2)) hsH hE htil hm0 hmh
      (herrf (2*u) ((2*u+1)^2)) hη hCsT.le hCsT_le hε₁.le hsq hF _ hvalid
    have htw : ∀ a, windowTower hs u radT rad' (x a) (Fin.last s.J) =
        (Transition.terminal (s := s) false).inputWindow hs true
          (Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x a} u)
          (2*Rad (2*u) ((2*u+1)^2)) := fun a => by
      rw [← hradT]
      unfold windowTower
      exact Fin.reverseInduction_last (motive := fun i => Finset (s.LevelSite true i))
    rw [hSdi 0 (Nat.zero_le _) (Fin.last s.J) rfl, funext htw]
    exact h'
  have hcast : ∀ (a : Fin m) (i : Fin s.J), windowTower hs u radT rad' (x a) i.castSucc =
      (Transition.forward i).inputWindow hs true (windowTower hs u radT rad' (x a) i.succ)
        (2*rad' (s.J-(i.val+1))) := by
    intro a i
    unfold windowTower
    exact Fin.reverseInduction_castSucc (motive := fun i => Finset (s.LevelSite true i)) i
  have hwv : ∀ d < j, ∀ i : Fin s.J, i.val = s.J-d-1 →
      (Transition.forward i).windowsValid true
        (fun a => windowTower hs u radT rad' (x a) i.succ) (2*ρ d) ((2*ρ d+1)^2) := by
    intro d hd i hi
    have hk : s.J - i.succ.val = d := by
      rw [Fin.val_succ]; omega
    have h' := htow i.succ
    simp only [hk, hρd d hd] at h'
    exact ⟨fun a => ⟨(h'.1 (x a)).1, (h'.1 (x a)).2.1⟩,
      hcount i.succ (fun y => windowTower hs u radT rad' y i.succ) _ h'.2⟩
  have hmid : ∀ d, d+1 < j → Sd d ≤ Sd (d+1) + (h:ℝ)^2 * (2*η) := by
    intro d hd
    have hdj : d < j := by omega
    obtain ⟨i, hi⟩ : ∃ i : Fin s.J, i.val = s.J-d-1 := ⟨⟨s.J-d-1, by omega⟩, rfl⟩
    have hk : s.J-(i.val+1) = d := by omega
    have hr : rad' (s.J-(i.val+1)) = rad d := by
      rw [hk]; exact hrad'lt d hdj (by omega)
    have h' := forward_step (hfw (2*ρ d) ((2*ρ d+1)^2)) hsH hE htil hm0 hmh (herrf _ _) hη
      (hCsf _ _).le (hCsf_le d hdj) hε₁.le hsq i (by omega) _ (hwv d hdj i hi)
    have hc : ∀ a, (Transition.forward i).inputWindow hs true
        (windowTower hs u radT rad' (x a) i.succ) (2*Rad (2*ρ d) ((2*ρ d+1)^2)) =
        windowTower hs u radT rad' (x a) i.castSucc := by
      intro a; rw [hcast a i, hr, hrad]
    rw [hSdi d (by omega) i.succ (by rw [Fin.val_succ]; omega),
      hSdi (d+1) (by omega) i.castSucc (by rw [Fin.val_castSucc]; omega), ← funext hc]
    exact h'
  -- the noisy step
  have hfirst : Sd (j-1) ≤ (h:ℝ)^2 * (2*η) + (h:ℝ)^2 * η := by
    have hdj : j-1 < j := by omega
    obtain ⟨i, hi⟩ : ∃ i : Fin s.J, i.val = s.J-(j-1)-1 := ⟨⟨s.J-(j-1)-1, by omega⟩, rfl⟩
    have hk : s.J-(i.val+1) = j-1 := by omega
    have hr : rad' (s.J-(i.val+1)) = radC := by
      rw [hk]; simp only [hrad'2, ite_eq_left]
    have hc : ∀ a, (Transition.forward i).inputWindow hs true
        (windowTower hs u radT rad' (x a) i.succ) (2*radC) =
        windowTower hs u radT rad' (x a) i.castSucc := by
      intro a; rw [hcast a i, hr]
    have hdepth : s.J - i.castSucc.val = j := by
      rw [Fin.val_castSucc]; omega
    have htj := htow i.castSucc
    simp only [hdepth] at htj
    have hoff : ∀ a, ∀ z : (Transition.forward i).inputWindow hs true
        (windowTower hs u radT rad' (x a) i.succ) (2*radC),
        ∃ b : Aset, z.val = placed s.L j (x a) b.val := by
      intro a z
      have hz : z.val ∈ windowTower hs u radT rad' (x a) i.castSucc := by
        rw [← hc a]; exact z.2
      obtain ⟨b, hb1, hb2, hb3⟩ := (htj.1 (x a)).2.2 _ hz
      rw [hsL] at hb1 hb2
      exact ⟨⟨b, hmemA _ hb1 hb2⟩, hb3⟩
    choose off hoff using hoff
    have h' := noisy_step hC hsH hE htil hm0 hmh herrC hη hCsC hCsC_le hε₁.le hsq hjJ i
      (by omega) _ (hwv (j-1) hdj i hi) Aset x off hoff π hπ hcost
    rw [hSdi (j-1) (by omega) i.succ (by rw [Fin.val_succ]; omega)]
    exact h'
  have htel := telescope Sd ((h:ℝ)^2 * (2*η)) (j-1) fun d hd => hmid d (by omega)
  have hj' : ((j-1 : ℕ) : ℝ) = (j:ℝ)-1 := by
    rw [Nat.cast_sub hj1, Nat.cast_one]
  rw [hj'] at htel
  have hpos : 0 ≤ (h:ℝ)^2 * η := by positivity
  nlinarith [hlast, htel, hfirst]

/-- t.tilt.local, Step 7 (P2:L5759–5764). -/
theorem _root_.SigmaModel.tiltTerminalSpin_of_recovery
    (hSpin : TiltSpinRecovery.Stmt) (hChord : CalEntropyChordTransfer.Stmt)
    (hTV : CalEntropyTransfer.Stmt.{0,0}) (hTower : TiltWindowTower.Stmt)
    (hSamp : CalSamplingLaw.Stmt) : TiltTerminalSpin.Stmt := by
  refine Tilt.calRules_mono (fun r hv h hfree => ?_)
    (Tilt.calRules_and hSpin (Tilt.calRules_and hChord hTV))
  obtain ⟨H₁, hH₁, h1⟩ := h.1 hfree
  obtain ⟨H₂, _, h2⟩ := h.2.1
  obtain ⟨H₃, _, h3⟩ := h.2.2
  refine ⟨max H₁ (max H₂ H₃), hH₁.trans (le_max_left _ _), fun H hH u δ hδ => ?_⟩
  obtain ⟨j, hj1, h1⟩ := h1 H ((le_max_left _ _).trans hH)
  have h2 := h2 H (((le_max_left _ _).trans (le_max_right _ _)).trans hH) j
  have h3 := h3 H (((le_max_right _ _).trans (le_max_right _ _)).trans hH) j
  have hn3 : 3 ≤ r.n := hv.1
  have hrL : 2 ≤ r.L := by
    have : 10 ≤ r.L := hv.2.1
    omega
  obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = δ / (2*(j+1)+1) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; positivity
  -- the radius and constant of one forward step, as functions of the window data
  have hstep : ∀ diam mult : ℕ, ∃ rad : ℕ, 1 ≤ rad ∧ ∃ C c Cs : ℝ, 0 < C ∧ 0 < c ∧ 0 < Cs ∧
      C * Real.exp (-c*rad) ≤ η ∧ FwdBound r H j diam mult rad C c Cs := by
    intro diam mult
    obtain ⟨C, c, hC, hc, h⟩ := h3 diam mult
    obtain ⟨rad, hrad, herr⟩ := exists_radius C c η hc hη
    obtain ⟨Cs, hCs, h⟩ := h rad hrad
    exact ⟨rad, hrad, C, c, Cs, hC, hc, hCs, herr, h⟩
  choose Rad hRad Cf cf Csf hCf hcf hCsf herrf hfw using hstep
  -- the last cutoff
  obtain ⟨radT, hradT⟩ : ∃ n, n = Rad (2*u) ((2*u+1)^2) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ f, f = radiusSeq Rad (u+2*radT) := ⟨_, rfl⟩
  -- the noisy step
  obtain ⟨radC, hradC, CC, cC, CsC, hCC, hcC, hCsC, herrC, hC⟩ :
      ∃ rad : ℕ, 1 ≤ rad ∧ ∃ C c Cs : ℝ, 0 < C ∧ 0 < c ∧ 0 < Cs ∧ C * Real.exp (-c*rad) ≤ η ∧
        ChordBound r H j (2*ρ (j-1)) ((2*ρ (j-1)+1)^2) rad C c Cs := by
    obtain ⟨C, c, hC, hc, h⟩ := h2 (2*ρ (j-1)) ((2*ρ (j-1)+1)^2)
    obtain ⟨rad, hrad, herr⟩ := exists_radius C c η hc hη
    obtain ⟨Cs, hCs, h⟩ := h rad hrad
    exact ⟨rad, hrad, C, c, Cs, hC, hc, hCs, herr, h⟩
  obtain ⟨rad', hrad'⟩ : ∃ f : ℕ → ℕ,
      f = fun d => if d = j-1 then radC else Rad (2*ρ d) ((2*ρ d+1)^2) := ⟨_, rfl⟩
  -- the offsets of the fine window
  obtain ⟨Aset, hAne, hmemA⟩ := exists_offsets (r.L^j*(towerRadius u radT rad' j+1))
  obtain ⟨δ', hδ'⟩ : ∃ x, x = η / CsC := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := hδ' ▸ div_pos hη hCsC
  obtain ⟨h₀, β₀, ε₀, hh₀, hβ₀, hε₀, hspin⟩ := h1 j le_rfl Aset hAne δ' hδ'0
  -- one entropy tolerance for the finitely many steps
  have hent : ∀ Cs : ℝ, 0 < Cs → ∃ ε : ℝ, 0 < ε ∧ Real.sqrt (Cs*ε) ≤ η := fun Cs hCs =>
    exists_entropy Cs η hCs hη
  obtain ⟨CsM, hCsM⟩ : ∃ x : ℝ, x = Csf (2*u) ((2*u+1)^2) + CsC +
      ∑ d ∈ Finset.range j, Csf (2*ρ d) ((2*ρ d+1)^2) := ⟨_, rfl⟩
  have hCsM0 : 0 < CsM := by
    have : 0 ≤ ∑ d ∈ Finset.range j, Csf (2*ρ d) ((2*ρ d+1)^2) :=
      Finset.sum_nonneg fun d _ => (hCsf _ _).le
    have := hCsf (2*u) ((2*u+1)^2)
    rw [hCsM]; linarith
  obtain ⟨ε₁, hε₁, hsq⟩ := hent CsM hCsM0
  obtain ⟨β₁, hβ₁⟩ := large_depth r.n r.L H (r.C₁+2) j hn3 hrL
  refine ⟨h₀, max β₀ β₁, min ε₀ ε₁, hh₀, hβ₀.trans (le_max_left _ _), lt_min hε₀ hε₁, ?_⟩
  intro s hs D hsH hβ _ E hE hsupp o h hh hw T hTp hKL _
  have hCI := hE.1
  have hsn : s.n = r.n := hCI.1
  have hsL : s.L = r.L := hCI.2.1
  have hmesh : s.mesh = r.t.mesh := hCI.2.2.1
  have hsD : s.D₀ = r.C₁+2 := hCI.2.2.2.1
  have hjJ : j ≤ s.J := by
    have := hβ₁ s.β ((le_max_right _ _).trans hβ)
    unfold Schedule.J
    rw [hsn, hsL, hsH, hsD]
    exact this
  have := s.levelNeZero hs true (Fin.last s.J)
  have : NeZero (s.sideAt true (s.J : ℕ)) := this
  -- measurability of the sampled output
  have hF : Measurable (Cal.output (K := s.mesh) E.samplers :
      VArray s true (Fin.last s.J) → Level s true (Fin.last s.J)) := by
    have hmesh2 : 2 ≤ s.mesh := by
      rw [hmesh]
      unfold Cal.Rules.Valid at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hv
      exact h
    have h8 : 8 ≤ r.a₂ := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hv
      exact h.le
    have hleg : 3 ≤ s.sideAt true s.J / s.mesh := by
      rw [hmesh]; exact hCI.2.2.2.2.2.1 true s.J le_rfl
    have : NeZero (s.sideAt true (s.J : ℕ) / s.mesh) := ⟨by omega⟩
    obtain ⟨cK, hcK, hpieces⟩ := hE.2.2.1
    exact (hSamp s.n (by omega) s.mesh (s.sideAt true s.J) hmesh2 hleg r.a₂ r.cut h8 cK hcK
      E.samplers hpieces (fun _ => 0) measurable_const ⟨0, by simp⟩).1
  obtain ⟨F, hF_def⟩ : ∃ F : Run s true → Level s true (Fin.last s.J),
      F = fun z => Cal.output (K := s.mesh) E.samplers z.ω := ⟨_, rfl⟩
  have hFm : Measurable F := by
    have : Measurable (Run.ω (s := s) (ref := true)) := by unfold Run.ω; fun_prop
    rw [hF_def]; exact hF.comp this
  dsimp only
  rw [show (fun z : Run s true => Cal.output (K := s.mesh) E.samplers z.ω) = F from hF_def.symm]
  obtain ⟨hPp, _⟩ := hE.2.2.2.1
  have hfin : klDiv T E.P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hac : T ≪ E.P := by
    by_contra hcon
    exact hfin (klDiv_of_not_ac hcon)
  have hK0 : klDiv E.P E.P = 0 := klDiv_self _
  have hKLr : (klDiv T E.P).toReal + (klDiv E.P E.P).toReal ≤ min ε₀ ε₁ * (h:ℝ)^2 := by
    rw [hK0, ENNReal.toReal_zero, add_zero]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_min hε₀.le hε₁.le) (sq_nonneg _)) hKL
  obtain ⟨Cen, hCen⟩ : ∃ C, C = interiorCentres (square o h) u := ⟨_, rfl⟩
  have hCenG : Cen ⊆ square o h := hCen ▸ Finset.filter_subset _ _
  have hGh : (square o h).card ≤ h^2 := card_square_le o h
  have h_pos : 0 < h := lt_of_lt_of_le hh₀ hh
  unfold windowVariation
  rw [← hCen]
  obtain ⟨out, hout⟩ : ∃ out : ∀ x : s.LevelSite true (Fin.last s.J), Run s true → Config
      (Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x} u) s.n,
      out = fun x z => restrictField (Compact.neighbourhood {x} u) (F z) := ⟨_, rfl⟩
  have houtm : ∀ x, Measurable (out x) := fun x => by
    rw [hout]
    have : Measurable (restrictField (X := Sph s.n)
        (Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x} u)) := by
      unfold restrictField; fun_prop
    exact this.comp hFm
  have hmap : ∀ (μ : Measure (Run s true)) (x : s.LevelSite true (Fin.last s.J)),
      (μ.map F).map (restrictField (Compact.neighbourhood {x} u)) = μ.map (out x) := by
    intro μ x
    rw [Measure.map_map (by unfold restrictField; fun_prop) hFm, hout]
    rfl
  change (∑ x ∈ Cen, Bg.tv ((T.map F).map (restrictField (Compact.neighbourhood {x} u)))
    ((E.P.map F).map (restrictField (Compact.neighbourhood {x} u)))) / (h:ℝ≥0∞)^2 ≤ _
  simp_rw [hmap]
  have htvfin : ∀ x, Bg.tv (T.map (out x)) (E.P.map (out x)) ≠ ∞ := fun x => tv_ne_top _ _
  have hkey : (∑ x ∈ Cen, (Bg.tv (T.map (out x)) (E.P.map (out x))).toReal) ≤ δ * (h:ℝ)^2 := by
    rcases Cen.eq_empty_or_nonempty with hce | hce
    · rw [hce, Finset.sum_empty]; positivity
    set m := Cen.card with hm
    have hm0 : 0 < m := Finset.card_pos.mpr hce
    have hmh : (m:ℝ) ≤ (h:ℝ)^2 := by
      exact_mod_cast (Finset.card_le_card hCenG).trans hGh
    let x : Fin m → s.LevelSite true (Fin.last s.J) := fun a => (Cen.equivFin.symm a).val
    have hx : Function.Injective x := fun a b h =>
      Cen.equivFin.symm.injective (Subtype.ext h)
    have hsumx : ∀ f : s.LevelSite true (Fin.last s.J) → ℝ, ∑ a, f (x a) = ∑ y ∈ Cen, f y := by
      intro f
      rw [← Finset.sum_coe_sort Cen f]
      exact Equiv.sum_comp Cen.equivFin.symm (fun y : Cen => f y.val)
    have hδη : δ = (2*(j+1)+1) * η := by
      rw [hη_def]; field_simp
    rw [← hsumx fun y => (Bg.tv (T.map (out y)) (E.P.map (out y))).toReal]
    obtain ⟨π, hπ, hcost⟩ := hspin s hs D hsH ((le_max_left _ _).trans hβ) hjJ E hE hsupp o h
      hh hw T (hKL.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))))
    let xG : Fin m → square o h := fun a => ⟨x a, hCenG (Cen.equivFin.symm a).2⟩
    have hxG : Function.Injective xG := fun a b h =>
      hx (by simpa [xG] using congrArg Subtype.val h)
    have htot : (∑ a, ∫⁻ z, edist z.1 z.2 ∂π (xG a)) ≤ ENNReal.ofReal (η / CsC * (h:ℝ)^2) := by
      have hGne : (Finset.univ : Finset (square o h)).card ≠ 0 := by
        have := Finset.card_pos.mpr (hce.mono hCenG)
        rw [Finset.card_univ, Fintype.card_coe]; omega
      refine sum_integral_le xG hxG Finset.univ (fun _ => Finset.mem_univ _)
        (fun y => ∫⁻ z, edist z.1 z.2 ∂π y) (η / CsC) h
        (div_nonneg hη.le hCsC.le) hGne ?_ ?_
      · rw [Finset.card_univ, Fintype.card_coe]; exact_mod_cast hGh
      · rw [Finset.card_univ, Fintype.card_coe]; rw [← hδ']; exact hcost
    have htil : Tilted E T ε₁ h := ⟨hTp, hac, hfin,
      hKLr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))⟩
    have hest := sum_estimate hTower (u := u) hj1 Rad Cf cf Csf hη hCsf herrf hfw ρ
      (by rw [hρ, hradT]) rad' hrad' hC herrC hCsC hCsM hε₁ hsq hsH hE htil hsL hjJ hF
      hm0 hmh x hx Aset (by rw [← hradT]; exact hmemA) (fun a => π (xG a))
      (fun a => hπ (xG a)) htot
    rw [hδη, hout, hF_def]
    exact hest
  have hh2 : ((h:ℝ≥0∞))^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast h_pos.ne')
  rw [ENNReal.div_le_iff hh2 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
  have : (∑ x ∈ Cen, Bg.tv (T.map (out x)) (E.P.map (out x))) =
      ENNReal.ofReal (∑ x ∈ Cen, (Bg.tv (T.map (out x)) (E.P.map (out x))).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_toReal (htvfin x)).symm
  rw [this, ← ENNReal.ofReal_natCast h, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hδ.le]
  exact ENNReal.ofReal_le_ofReal hkey

end SigmaModel.Tilt.TerminalAsm
