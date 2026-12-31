module

public import SigmaModel.Statements.Spin.VarianceSum
public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Statements.Spin.Rows
public import SigmaModel.Statements.Obs.Assembly
public import SigmaModel.Statements.Bg.Laws.CondTower
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Group.Measure

/-! t.spin.variance (L3652–L3659, L3785–L3802), assembled from the finite variance
sum, the planar decomposition and the laws of the regular tower. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace SigmaModel

noncomputable section


/-- Normalization commutes with pushforward. -/
private theorem normalize_map {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (ν : Measure α) {T : α → γ} (hT : Measurable T) :
    (normalize ν).map T = normalize (ν.map T) := by
  rw [normalize, normalize, Measure.map_smul _ hT.aemeasurable,
    Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ]

private theorem map_withDensity_comp {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {P : Measure α} {P' : Measure γ} {T : α → γ} (hT : MeasurePreserving T P P')
    {F : γ → ℝ≥0∞} (hF : Measurable F) :
    (P.withDensity (F ∘ T)).map T = P'.withDensity F := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs]
  exact hT.setLIntegral_comp_preimage hs hF

/-- A real array as a complex one. -/
private def ofR (u : Lattice →₀ ℝ) : Lattice →₀ ℂ := u.mapRange (fun t : ℝ => (t : ℂ)) (by simp)
private def reC (c : Lattice →₀ ℂ) : Lattice →₀ ℝ := c.mapRange Complex.re (by simp)
private def imC (c : Lattice →₀ ℂ) : Lattice →₀ ℝ := c.mapRange Complex.im (by simp)

private theorem split (c : Lattice →₀ ℂ) : c = ofR (reC c) + Complex.I • ofR (imC c) := by
  ext x
  simp [ofR, reC, imC, mul_comm Complex.I, Complex.re_add_im]

private theorem sum_reC (c : Lattice →₀ ℂ) (h : c.sum (fun _ a => a) = 0) :
    (reC c).sum (fun _ a => a) = 0 := by
  rw [reC, Finsupp.sum_mapRange_index (by simp)]
  have := congrArg Complex.re h
  simpa [Finsupp.sum] using this

private theorem sum_imC (c : Lattice →₀ ℂ) (h : c.sum (fun _ a => a) = 0) :
    (imC c).sum (fun _ a => a) = 0 := by
  rw [imC, Finsupp.sum_mapRange_index (by simp)]
  have := congrArg Complex.im h
  simpa [Finsupp.sum] using this

private theorem sum_ofR (u : Lattice →₀ ℝ) (h : u.sum (fun _ a => a) = 0) :
    (ofR u).sum (fun _ a => a) = 0 := by
  rw [ofR, Finsupp.sum_mapRange_index (by simp)]
  have := congrArg (fun t : ℝ => (t : ℂ)) h
  simpa [Finsupp.sum] using this

private theorem fourier_add (c d : Lattice →₀ ℂ) (p : Fin 2 → ℝ) :
    spinFourier (c + d) p = spinFourier c p + spinFourier d p := by
  unfold spinFourier
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

private theorem fourier_smul (t : ℂ) (c : Lattice →₀ ℂ) (p : Fin 2 → ℝ) :
    spinFourier (t • c) p = t * spinFourier c p := by
  unfold spinFourier
  rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun x _ => by ring

private theorem fourier_neg (u : Lattice →₀ ℝ) (p : Fin 2 → ℝ) :
    spinFourier (ofR u) (-p) = star (spinFourier (ofR u) p) := by
  unfold spinFourier ofR
  rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp),
    Finsupp.sum, Finsupp.sum, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', Bg.latticeWave, Bg.latticeWave]
  congr 1
  · simp
  · rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Fin.sum_univ_two]
    ring

private theorem symbol_neg (p : Fin 2 → ℝ) : latticeSymbol (-p) = latticeSymbol p := by
  simp [latticeSymbol]

/-- The energy of an array with the mixed term displayed. -/
private def cross (u v : Lattice →₀ ℝ) (x : Fin 2 → ℝ) : ℝ :=
  let p : Fin 2 → ℝ := fun μ => 2 * Real.pi * x μ;
  (-2) * (star (spinFourier (ofR u) p) * spinFourier (ofR v) p).im / latticeSymbol p

private theorem energy_split (c : Lattice →₀ ℂ) (x : Fin 2 → ℝ) :
    spinFourierEnergy latticeSymbol (spinFourier c) x =
      spinFourierEnergy latticeSymbol (spinFourier (ofR (reC c))) x +
      spinFourierEnergy latticeSymbol (spinFourier (ofR (imC c))) x + cross (reC c) (imC c) x := by
  unfold spinFourierEnergy cross
  dsimp only
  set p : Fin 2 → ℝ := fun μ => 2 * Real.pi * x μ
  have h : spinFourier c p = spinFourier (ofR (reC c)) p +
      Complex.I * spinFourier (ofR (imC c)) p := by
    conv_lhs => rw [split c]
    rw [fourier_add, fourier_smul]
  rw [h, ← add_div, ← add_div]
  congr 1
  set a := spinFourier (ofR (reC c)) p
  set b := spinFourier (ofR (imC c)) p
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private theorem cross_neg (u v : Lattice →₀ ℝ) (x : Fin 2 → ℝ) : cross u v (-x) = -cross u v x := by
  unfold cross
  have hp : (fun μ => 2 * Real.pi * (-x) μ) = -(fun μ => 2 * Real.pi * x μ) := by
    ext μ; simp
  dsimp only
  rw [hp, symbol_neg, fourier_neg, fourier_neg]
  simp [Complex.mul_im]
  ring

private theorem cube_neg :
    (fun x : Fin 2 → ℝ => -x) ⁻¹' Bg.unitMomentumCube = Bg.unitMomentumCube := by
  ext x
  simp only [Bg.unitMomentumCube, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.neg_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => by linarith [h2 i], fun i => by linarith [h1 i]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => by linarith [h2 i], fun i => by linarith [h1 i]⟩

private theorem cross_integral (u v : Lattice →₀ ℝ) :
    ∫ x in Bg.unitMomentumCube, cross u v x = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure (Fin 2 → ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.neg (Fin 2 → ℝ)).measurableEmbedding (cross u v) Bg.unitMomentumCube
  rw [cube_neg] at h
  simp only [cross_neg, integral_neg] at h
  linarith

/-- The splitting which the variance theorem needs. -/
private theorem spinMinusSq_split (hI : SpinMinusIntegrable.Stmt) (c : Lattice →₀ ℂ)
    (h : c.sum (fun _ a => a) = 0) :
    spinMinusSq c = spinMinusSq (ofR (reC c)) + spinMinusSq (ofR (imC c)) := by
  have h1 := hI _ h
  have h2 := hI _ (sum_ofR _ (sum_reC c h))
  have h3 := hI _ (sum_ofR _ (sum_imC c h))
  have h4 : IntegrableOn (cross (reC c) (imC c)) Bg.unitMomentumCube := by
    refine ((h1.sub h2).sub h3).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, energy_split c x]
    ring
  unfold spinMinusSq
  simp_rw [energy_split c]
  have e := integral_add (h2.add h3) h4
  simp only [Pi.add_apply] at e
  rw [e, cross_integral, add_zero, integral_add h2 h3]


private theorem vector_apply {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    (u : Lattice →₀ ℝ)
    (q : Config G n) (s : Fin n) :
    spinVarianceVector T u q s = u.sum fun x a => a * (q (T.proj x) : Amb n) s := by
  unfold spinVarianceVector Finsupp.sum
  simp

private theorem observable_real {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    (u : Lattice →₀ ℝ)
    (q : Config G n) (s : Fin n) :
    ‖spinVarianceObservable T s (ofR u) q‖ ^ 2 = (spinVarianceVector T u q s) ^ 2 := by
  have h : spinVarianceObservable T s (ofR u) q = ((spinVarianceVector T u q s : ℝ) : ℂ) := by
    rw [vector_apply, spinVarianceObservable, ofR, Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum]
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem continuous_vector {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    (u : Lattice →₀ ℝ) :
    Continuous (spinVarianceVector (n := n) T u) := by
  unfold spinVarianceVector Finsupp.sum
  fun_prop

/-- L3798. -/
private theorem component_moment (hR : Bg.CondLawRotation.Stmt) {n R : ℕ} [NeZero R]
    (hn : 0 < n) (β : ℝ)
    (T : Periods (Site R R)) (u : Lattice →₀ ℝ) (s : Fin n) :
    Integrable (fun q => ‖spinVarianceObservable T s (ofR u) q‖ ^ 2) (torusLaw β R R n) ∧
    (∫ q, ‖spinVarianceObservable T s (ofR u) q‖ ^ 2 ∂torusLaw β R R n) =
      (∫ q, ‖spinVarianceVector T u q‖ ^ 2 ∂torusLaw β R R n) / n := by
  let _ := isProbabilityMeasure_torusLaw (n := n) hn β R R
  have hc (t : Fin n) :
      Continuous fun q : Config (Site R R) n => (spinVarianceVector T u q t) ^ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) t).continuous.comp (continuous_vector T u)).pow 2
  have hi (t : Fin n) : Integrable (fun q => (spinVarianceVector T u q t) ^ 2)
      (torusLaw β R R n) :=
    (hc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hst (t : Fin n) : (∫ q, (spinVarianceVector T u q t) ^ 2 ∂torusLaw β R R n) =
      ∫ q, (spinVarianceVector T u q s) ^ 2 ∂torusLaw β R R n := by
    let g : Amb n ≃ₗᵢ[ℝ] Amb n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap s t)
    have hmap := (hR n R R β ∅ (fun _ => ⟨EuclideanSpace.single s 1, by simp⟩) g).2.2
    have hm : Measurable (rotConfig g : Config (Site R R) n → Config (Site R R) n) := by
      refine (continuous_pi fun x => Continuous.subtype_mk ?_ _).measurable
      exact g.continuous.comp (continuous_subtype_val.comp (continuous_apply x))
    conv_lhs => rw [← hmap]
    rw [integral_map hm.aemeasurable (hc t).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [vector_apply]
    congr 1
    refine Finsupp.sum_congr fun x _ => ?_
    congr 1
    change (g (q (T.proj x) : Amb n)) t = _
    simp [g, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  simp_rw [observable_real]
  refine ⟨hi s, ?_⟩
  have hsum : (∫ q, ‖spinVarianceVector T u q‖ ^ 2 ∂torusLaw β R R n) =
      n * ∫ q, (spinVarianceVector T u q s) ^ 2 ∂torusLaw β R R n := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ fun t _ => hi t]
    simp [hst]
  rw [hsum]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Translations -/

private theorem energy_translate {l n : ℕ} [NeZero l] (β : ℝ)
    (q : Config (Site l l) n) (a : Site l l) :
    torusEnergy β (fun x => q (x + a)) = torusEnergy β q := by
  have huniv (i : Fin 2) : bondsMeeting (Finset.univ : Finset (Site l l)) i = Finset.univ := by
    ext x; simp [bondsMeeting]
  simp only [torusEnergy, energyOn, huniv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight a) fun x => bondEnergy β q x i]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bondEnergy, Equiv.coe_addRight, add_right_comm]

/-- L3657: the law of the torus does not depend on the origin. -/
private theorem law_translate {l n : ℕ} [NeZero l] (hn : 0 < n) (β : ℝ) (a : Site l l) :
    MeasurePreserving (fun (q : Config (Site l l) n) x => q (x + a))
      (torusLaw β l l n) (torusLaw β l l n) := by
  let _ : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let T (q : Config (Site l l) n) : Config (Site l l) n := fun x => q (x + a)
  let d (q : Config (Site l l) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hT : MeasurePreserving T (productUnif (Site l l) n) (productUnif (Site l l) n) := by
    let e := Equiv.addRight a
    let E := MeasurableEquiv.piCongrLeft (fun _ : Site l l => Sph n) e.symm
    have hE : (E : Config (Site l l) n → Config (Site l l) n) = T := by
      funext q x
      change Equiv.piCongrLeft (fun _ : Site l l => Sph n) e.symm q x = q (e x)
      simpa only [Equiv.symm_apply_apply] using
        Equiv.piCongrLeft_apply_apply (fun _ : Site l l => Sph n) e.symm q (e x)
    rw [← hE]
    exact measurePreserving_piCongrLeft (fun _ : Site l l => sphUnif n) e.symm
  have hd : Measurable d :=
    (Real.continuous_exp.comp (continuous_energyOn β Finset.univ).neg).measurable.ennreal_ofReal
  have hcomp : d ∘ T = d := funext fun q => by
    simp only [Function.comp_apply, d, T, energy_translate]
  have hmap := map_withDensity_comp hT hd
  rw [hcomp] at hmap
  refine ⟨hT.measurable, ?_⟩
  unfold torusLaw
  change (normalize ((productUnif (Site l l) n).withDensity d)).map T = normalize _
  rw [normalize_map _ hT.measurable, hmap]

/-- Move an array by `-o`. -/
private def shift (o : Lattice) (c : Lattice →₀ ℂ) : Lattice →₀ ℂ :=
  Finsupp.equivMapDomain (Equiv.addLeft (-o)) c

private theorem shift_sum {E : Type} [AddCommMonoid E] (o : Lattice) (c : Lattice →₀ ℂ)
    (f : Lattice → ℂ → E) : (shift o c).sum f = c.sum fun x a => f (-o + x) a := by
  rw [shift, Finsupp.sum_equivMapDomain]
  rfl

private theorem shift_support (o : Lattice) (c : Lattice →₀ ℂ) (S : Finset Lattice)
    (h : c.support ⊆ S.image (fun x => o + x)) : (shift o c).support ⊆ S := by
  intro y hy
  have h1 : o + y ∈ c.support := by
    simp only [shift, Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hy ⊢
    simpa using hy
  obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp (h h1)
  rwa [← add_left_cancel hz']

private theorem shift_minus (o : Lattice) (c : Lattice →₀ ℂ) :
    spinMinusSq (shift o c) = spinMinusSq c := by
  unfold spinMinusSq
  congr 1
  funext x
  unfold spinFourierEnergy
  dsimp only
  congr 2
  set p : Fin 2 → ℝ := fun μ => 2 * Real.pi * x μ
  have h : spinFourier (shift o c) p = Bg.latticeWave (fun μ => (p μ : ℂ)) o * spinFourier c p := by
    unfold spinFourier
    rw [shift_sum, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [mul_left_comm]
    congr 1
    unfold Bg.latticeWave
    rw [← Complex.exp_add]
    congr 1
    simp [Fin.sum_univ_two]
    ring
  rw [h, norm_mul]
  have : ‖Bg.latticeWave (fun μ => (p μ : ℂ)) o‖ = 1 := by
    unfold Bg.latticeWave
    rw [mul_comm, show (∑ μ, (p μ : ℂ) * (o μ : ℂ)) = ((∑ μ, p μ * o μ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I]
  rw [this, one_mul]

/-- L3657 and L3664: the statement for a cell at the origin gives it for every lifted square. -/
private theorem bound_translate {n R : ℕ} [NeZero R] (hn : 0 < n) (L j : ℕ) (β B A : ℝ) (s : Fin n)
    (o : Lattice) (c : Lattice →₀ ℂ)
    (h : SpinVarianceBound (R := R) L j β B A s (shift o c)) :
    SpinVarianceBound (R := R) L j β B A s c := by
  let T := Periods.square R R
  have hobs (q : Config (Site R R) n) :
      spinVarianceObservable T s (shift o c) (fun x => q (x + T.proj o)) =
      spinVarianceObservable T s c q := by
    unfold spinVarianceObservable
    rw [shift_sum]
    refine Finsupp.sum_congr fun x _ => ?_
    simp
  have hp := law_translate (n := n) hn β (T.proj o)
  unfold SpinVarianceBound at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hc : Continuous fun q : Config (Site R R) n =>
      ‖spinVarianceObservable T s (shift o c) q‖ ^ 2 := by
    unfold spinVarianceObservable Finsupp.sum
    fun_prop
  refine ⟨?_, ?_⟩
  · have := (hp.integrable_comp hc.aestronglyMeasurable).2 h1
    refine this.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply]
    rw [hobs]
  · have e : (∫ q, ‖spinVarianceObservable T s c q‖ ^ 2 ∂torusLaw β R R n) =
        ∫ q, ‖spinVarianceObservable T s (shift o c) q‖ ^ 2 ∂torusLaw β R R n := by
      have h3 := integral_map (μ := torusLaw β R R n) hp.measurable.aemeasurable
        (f := fun q => ‖spinVarianceObservable T s (shift o c) q‖ ^ 2)
        (by rw [hp.map_eq]; exact hc.aestronglyMeasurable)
      rw [hp.map_eq] at h3
      rw [h3]
      simp_rw [hobs]
    rw [shift_minus, shift_sum] at h2
    rw [e]
    exact h2

/-- The absolute mass. -/
private def mass (u : Lattice →₀ ℝ) : ℝ := ∑ x ∈ u.support, |u x|

private theorem mass_nonneg (u : Lattice →₀ ℝ) : 0 ≤ mass u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem card_cell (d : ℕ) (Y : Lattice) : (spinDescendants d Y none).card ≤ d ^ 2 := by
  refine Finset.card_image_le.trans ?_
  simp [spinCellOffsets]

private theorem mass_sq (L j : ℕ) (u : Lattice →₀ ℝ)
    (hu : u.support ⊆ spinDescendants (L ^ j) 0 none) :
    mass u ^ 2 ≤ spinArraySizeSq L j u := by
  have h1 : mass u ^ 2 ≤ (u.support.card : ℝ) * ∑ x ∈ u.support, |u x| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : (u.support.card : ℝ) ≤ ((L : ℝ) ^ j) ^ 2 := by
    exact_mod_cast (Finset.card_le_card hu).trans (card_cell _ _)
  simp only [sq_abs] at h1
  refine h1.trans ?_
  unfold spinArraySizeSq Finsupp.sum
  exact mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem index_ordinary (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) :
    (ordinaryGrid φ L).index x = fun μ => x μ / L := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs : ∀ μ, (ordinaryGrid φ L).slope x μ + ((ordinaryGrid φ L).side : ℤ) ^ 2 = L *
      (2 * x μ + 1) := by
    intro μ
    obtain ⟨a0, a1⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases μ
    · refine (congrArg (· + _) a0).trans ?_; simp [ordinaryGrid]; ring
    · refine (congrArg (· + _) a1).trans ?_; simp [ordinaryGrid]; ring
  funext μ
  have : (2 * (((ordinaryGrid φ L).side : ℕ) : ℤ) ^ 2) = L * (2 * L) := by
    simp [ordinaryGrid]; ring
  simp only [StepGrid.index, hs, this]
  rw [Int.mul_ediv_mul_of_pos _ _ hL', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  congr 1
  omega

private theorem ancestor_ordinary (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) (m : ℕ) :
    ancestor (fun _ => ordinaryGrid φ L) 0 x m = fun μ => x μ / (L : ℤ) ^ m := by
  induction m with
  | zero => simp [ancestor]
  | succ m ih =>
    rw [ancestor, ih, index_ordinary φ hL]
    funext μ
    rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ]

private theorem ancestor_cell (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (j : ℕ) {x : Lattice}
    (hx : x ∈ spinDescendants (L ^ j) 0 none) (m : ℕ) (hm : j ≤ m) :
    ancestor (fun _ => ordinaryGrid φ L) 0 x m = 0 := by
  rw [ancestor_ordinary φ hL]
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
  funext μ
  have h1 : ((k μ : ℕ) : ℤ) < (L : ℤ) ^ j := by exact_mod_cast (k μ).2
  have h2 : (L : ℤ) ^ j ≤ (L : ℤ) ^ m := pow_le_pow_right₀ (by exact_mod_cast hL) hm
  simp only [Pi.zero_apply, mul_zero, zero_add]
  exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast h1.trans_le h2)

private theorem zero_mem_cell (d : ℕ) (hd : 0 < d) : (0 : Lattice) ∈ spinDescendants d 0 none :=
  Finset.mem_image.mpr ⟨fun _ => ⟨0, hd⟩, by simp [spinCellOffsets], by funext μ; simp⟩

/-- The double sum on the support, with a uniform kernel bound. -/
private theorem quadratic_diff (u : Lattice →₀ ℝ) (m : ℕ)
    (Q Q' : ℕ → Lattice → Lattice → ℝ) (E : ℝ)
    (h : ∀ x ∈ u.support, ∀ y ∈ u.support, (∑ i ∈ Finset.range m, |Q i x y - Q' i x y|) ≤ E) :
    |∑ i ∈ Finset.range m, spinQuadratic (Q i) u - ∑ i ∈ Finset.range m, spinQuadratic (Q' i) u| ≤
      mass u ^ 2 * E := by
  have e : (∑ i ∈ Finset.range m, spinQuadratic (Q i) u) -
      (∑ i ∈ Finset.range m, spinQuadratic (Q' i) u) =
      ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y * ∑ i ∈ Finset.range m, (Q i x y - Q' i x y) := by
    rw [← Finset.sum_sub_distrib]
    simp only [spinQuadratic, Finsupp.sum, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [e]
  calc
    _ ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, |u x| * |u y| * E := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (h x hx y hy))
        (by positivity)
    _ = _ := by
      rw [mass, sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]

/-- The first moment of the combined row at depth `m`, from the coalesced rows. -/
private theorem row_moment (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (c E : ℝ) (hc : 0 ≤ c)
    (m : ℕ) (u : Lattice →₀ ℝ) (hu : u.sum (fun _ a => a) = 0) (o x₀ : Lattice)
    (h : ∀ x ∈ u.support, StarLe c o (fun z => predChain g C 0 m x z - predChain g C 0 m x₀ z) E)
    (S : Finset Lattice) :
    ∑ y ∈ S, euclNorm (y - o) * ‖spinPlanarRow g C m (ofR u) y‖ ≤ E * mass u := by
  have hrow (y : Lattice) : spinPlanarRow g C m (ofR u) y =
      ((∑ x ∈ u.support, u x * (predChain g C 0 m x y - predChain g C 0 m x₀ y) : ℝ) : ℂ) := by
    have h0 : ∑ x ∈ u.support, u x * predChain g C 0 m x₀ y = 0 := by
      rw [← Finset.sum_mul]
      have : ∑ x ∈ u.support, u x = 0 := hu
      rw [this, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
    rw [spinPlanarRow, ofR, Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum]
  have hw (y : Lattice) : euclNorm (y - o) ≤
      (1 + euclNorm (y - o)) ^ 3 * Real.exp (c * euclNorm (y - o)) := by
    have h0 : 0 ≤ euclNorm (y - o) := Real.sqrt_nonneg _
    have h1 : 1 ≤ Real.exp (c * euclNorm (y - o)) := Real.one_le_exp (mul_nonneg hc h0)
    have h2 : euclNorm (y - o) ≤ (1 + euclNorm (y - o)) ^ 3 := by
      nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]
    calc _ ≤ (1 + euclNorm (y - o)) ^ 3 * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc
    _ ≤ ∑ y ∈ S, ∑ x ∈ u.support, |u x| * ((1 + euclNorm (y - o)) ^ 3 *
          Real.exp (c * euclNorm (y - o)) * |predChain g C 0 m x y - predChain g C 0 m x₀ y|) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hrow, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ ((1 + euclNorm (y - o)) ^ 3 * Real.exp (c * euclNorm (y - o))) *
              ∑ x ∈ u.support, |u x * (predChain g C 0 m x y - predChain g C 0 m x₀ y)| :=
            mul_le_mul (hw y) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
              (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) 3)
                (Real.exp_nonneg _))
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by rw [abs_mul]; ring
    _ = ∑ x ∈ u.support, |u x| * ∑ y ∈ S, (1 + euclNorm (y - o)) ^ 3 *
          Real.exp (c * euclNorm (y - o)) * |predChain g C 0 m x y - predChain g C 0 m x₀ y| := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ ≤ ∑ x ∈ u.support, |u x| * E :=
      Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx S) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mass, mul_comm]

/-- The complex quadratic form of a real array. -/
private theorem quadratic_real (V : Lattice → Lattice → ℝ) (u : Lattice →₀ ℝ) :
    ((ofR u).sum fun x a => (ofR u).sum fun y b => (a * (star b) * (V x y : ℂ))).re =
      spinQuadratic V u := by
  have hin (x : Lattice) (a : ℂ) : ((ofR u).sum fun y b => (a * (star b) * (V x y : ℂ))) =
      u.sum fun y b => (a * (b : ℂ) * (V x y : ℂ)) := by
    rw [ofR, Finsupp.sum_mapRange_index (by simp)]
    simp
  simp only [hin]
  rw [ofR, Finsupp.sum_mapRange_index (by simp [Finsupp.sum])]
  simp only [spinQuadratic, Finsupp.sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem starLe_mono {c c' t t' : ℝ} {z : Lattice} {f : Lattice → ℝ}
    (hc : c' ≤ c) (ht : t ≤ t')
    (h : StarLe c z f t) : StarLe c' z f t' := fun S =>
  (Finset.sum_le_sum fun y _ => by
    have h0 : 0 ≤ euclNorm (y - z) := Real.sqrt_nonneg _
    gcongr).trans ((h S).trans ht)

/-! ### Step 4 for a real array -/

/-- `ϖ^{2(m-j)} ≤ 1/B` for the depth exponent `1/(2 log(1/ϖ)) ≤ h`. -/
private theorem contraction_depth {q h B : ℝ} (hq : 0 < q) (hq1 : q < 1) (hB : 1 ≤ B)
    (hh : 1 / (2 * -Real.log q) ≤ h) : (q ^ ⌈h * Real.log B⌉₊) ^ 2 ≤ B⁻¹ := by
  have hl : Real.log q < 0 := Real.log_neg hq hq1
  have hB0 : 0 < B := by linarith
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB
  have h1 : h * Real.log B ≤ (⌈h * Real.log B⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : 1 ≤ h * (2 * -Real.log q) := (div_le_iff₀ (by linarith)).1 hh
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_inv]
  push_cast
  have h3 : h * Real.log B * (2 * -Real.log q) ≤ ⌈h * Real.log B⌉₊ * (2 * -Real.log q) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h2 hlB]

/-- The margin at `j` leaves `R/L^m ≥ B/L` at `m = j + ⌈h log B⌉`. -/
private theorem margin_depth {L N j R : ℕ} {h B P : ℝ} (hL : 2 ≤ L) (hR : 3 ≤ R) (hB : 1 ≤ B)
    (hh : 0 ≤ h) (hP : h * Real.log L + 1 ≤ P) (hm : LocMargin L N j R R B P) :
    B / L ≤ (R : ℝ) / (L : ℝ) ^ (j + ⌈h * Real.log B⌉₊) := by
  obtain ⟨J, hj, -, hd, -, hbig⟩ := hm
  have hB0 : 0 < B := by linarith
  have hL0 : (0 : ℝ) < L := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hRJ : (L : ℝ) ^ J ≤ R := by exact_mod_cast Nat.le_of_dvd (by omega) hd
  set k := ⌈h * Real.log B⌉₊
  have hk : (L : ℝ) ^ k ≤ L * B ^ (h * Real.log L) := by
    have h1 : (k : ℝ) ≤ h * Real.log B + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hh (Real.log_nonneg hB))).le
    calc (L : ℝ) ^ k = (L : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (L : ℝ) ^ (h * Real.log B + 1) := Real.rpow_le_rpow_of_exponent_le hL1 h1
      _ = L * B ^ (h * Real.log L) := by
        rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
        congr 1
        rw [Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos hB0]
        congr 1
        ring
  have hsplit : (L : ℝ) ^ J = (L : ℝ) ^ (J - j) * (L : ℝ) ^ j := by
    rw [← pow_add]; congr 1; omega
  have hpow : B * B ^ (h * Real.log L) ≤ (L : ℝ) ^ (J - j) := by
    refine le_trans ?_ hbig
    calc B * B ^ (h * Real.log L) = B ^ (h * Real.log L + 1) := by
          rw [Real.rpow_add hB0, Real.rpow_one, mul_comm]
      _ ≤ B ^ P := Real.rpow_le_rpow_of_exponent_le hB hP
  rw [div_le_div_iff₀ hL0 (by positivity), pow_add]
  have hbh : 0 ≤ B ^ (h * Real.log L) := (Real.rpow_pos_of_pos hB0 _).le
  calc B * ((L : ℝ) ^ j * (L : ℝ) ^ k) ≤ B * ((L : ℝ) ^ j * (L * B ^ (h * Real.log L))) := by gcongr
    _ = (B * B ^ (h * Real.log L)) * (L : ℝ) ^ j * L := by ring
    _ ≤ (L : ℝ) ^ (J - j) * (L : ℝ) ^ j * L := by gcongr
    _ = (L : ℝ) ^ J * L := by rw [hsplit]
    _ ≤ R * L := by gcongr

private theorem exp_small {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : Real.exp (-c * x) ≤ (c * x)⁻¹ := by
  have h : c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  rw [neg_mul, Real.exp_neg]
  exact inv_anti₀ (mul_pos hc hx) h

private theorem size_ofR (L j : ℕ) (u : Lattice →₀ ℝ) :
    ((L : ℝ) ^ j) ^ 2 * (ofR u).sum (fun _ a => ‖a‖ ^ 2) = spinArraySizeSq L j u := by
  rw [ofR, Finsupp.sum_mapRange_index (by simp), spinArraySizeSq]
  simp

/-- The estimate for a real array on the cell at the origin. -/
private def SpinRealCell : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H ≥ H₀, ∀ mStar : ℕ, 1 ≤ mStar →
    ∃ A P₀ : ℝ, 0 < A ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (β B : ℝ) (j R : ℕ) [NeZero R], H ≤ β → b₀ ≤ B → 3 ≤ R →
      j ≤ gridTop n L H β → IsRemaining n β ((L : ℝ) ^ j) B →
      (IsFullWeakPeriod n L mStar H β R ∨
        LocMargin L (gridTop n L H β) j R R B Pper) →
    ∀ u : Lattice →₀ ℝ, u.sum (fun _ a => a) = 0 →
      u.support ⊆ spinDescendants (L ^ j) 0 none →
      ∀ s : Fin n, SpinVarianceBound (R := R) L j β B A s (ofR u)

/-- Step 4 (L3785-L3794) at fixed parameters. -/
private theorem planar_part {φ : ℝ → ℝ} {F : FormClass} {L j m R : ℕ} {B c₄ C₄ C₅ K₁ c₁ q : ℝ}
    (κ : Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (u : Lattice →₀ ℝ) (hL : 0 < L)
    (hsupp : u.support ⊆ spinDescendants (L ^ j) 0 none) (hu : u.sum (fun _ a => a) = 0)
    (hB0 : 0 < B) (hc₄ : 0 < c₄) (hC₄ : 0 < C₄) (hC₅ : 0 ≤ C₅) (hK₁ : 0 < K₁) (hc₁ : 0 < c₁)
    (hq : 0 < q)
    (himages : ∀ x ∈ spinDescendants (L ^ j) 0 none, ∀ y ∈ spinDescendants (L ^ j) 0 none,
      (∑ i ∈ Finset.range m,
        |spinPeriodCov (Periods.square R R) (fun _ => ordinaryGrid φ L) C i x y -
        spinPlanarCov (fun _ => ordinaryGrid φ L) C i x y|) ≤
        C₄ * Real.exp (-c₄ * ((R : ℝ) / (L : ℝ) ^ m)))
    (hBL : B / L ≤ (R : ℝ) / (L : ℝ) ^ m)
    (hrow : ∀ x ∈ spinDescendants (L ^ j) 0 none, StarLe c₁ 0 (fun z =>
      predChain (fun _ => ordinaryGrid φ L) C 0 m x z -
        predChain (fun _ => ordinaryGrid φ L) C 0 m 0 z) (K₁ * q ^ (m - j)))
    (hs1 : Summable fun y => ‖spinPlanarRow (fun _ => ordinaryGrid φ L) C m (ofR u) y‖)
    (hs2 : HasSum (spinPlanarRow (fun _ => ordinaryGrid φ L) C m (ofR u)) 0)
    (hid : spinMinusSq (ofR u) = (∑ i ∈ Finset.range m,
        ((ofR u).sum fun x a => (ofR u).sum fun y b => (a * (star b) *
          (spinPlanarCov (fun _ => ordinaryGrid φ L) C i x y : ℂ))).re) +
        ∫ p in Bg.unitMomentumCube, spinFourierEnergy (formSymbol κ)
          (spinRowFourier (spinPlanarRow (fun _ => ordinaryGrid φ L) C m (ofR u))) p)
    (hR : ∀ (o : Lattice) (v : Lattice → ℂ) (A : ℝ), 0 ≤ A → Summable (fun y => ‖v y‖) →
      HasSum v 0 → (∀ S : Finset Lattice, ∑ y ∈ S, euclNorm (y - o) * ‖v y‖ ≤ A) →
      let f := spinFourierEnergy (formSymbol κ) (spinRowFourier v)
      IntegrableOn f Bg.unitMomentumCube ∧ (∫ p in Bg.unitMomentumCube, f p) ≤ C₅ * A ^ 2)
    (hform : IsForm F κ) (hdepth : (q ^ (m - j)) ^ 2 ≤ B⁻¹) :
    |(∑ i ∈ Finset.range m, spinQuadratic
      (spinPeriodCov (Periods.square R R) (fun _ => ordinaryGrid φ L) C i) u) -
        spinMinusSq (ofR u)| ≤ (C₄ * (L / c₄) + C₅ * K₁ ^ 2) * spinArraySizeSq L j u / B := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set size := spinArraySizeSq L j u
  have hsize : 0 ≤ size := (sq_nonneg _).trans (mass_sq L j u hsupp)
  set W := ∑ i ∈ Finset.range m, spinQuadratic
    (spinPeriodCov (Periods.square R R) (fun _ => ordinaryGrid φ L) C i) u
  set W' := ∑ i ∈ Finset.range m, spinQuadratic
    (spinPlanarCov (fun _ => ordinaryGrid φ L) C i) u
  have hWW : |W - W'| ≤ C₄ * (L / c₄) * size / B := by
    have hx : Real.exp (-c₄ * ((R : ℝ) / (L : ℝ) ^ m)) ≤ L / c₄ / B := by
      have hBL0 : 0 < B / L := by positivity
      calc _ ≤ Real.exp (-c₄ * (B / L)) := by
            apply Real.exp_le_exp.2
            nlinarith
        _ ≤ (c₄ * (B / L))⁻¹ := exp_small hc₄ hBL0
        _ = _ := by field_simp
    have h1 := quadratic_diff u m
      (fun i => spinPeriodCov (Periods.square R R) (fun _ => ordinaryGrid φ L) C i)
      (fun i => spinPlanarCov (fun _ => ordinaryGrid φ L) C i) (C₄ * (L / c₄ / B))
      (fun x hx' y hy => (himages x (hsupp hx') y (hsupp hy)).trans
        (mul_le_mul_of_nonneg_left hx hC₄.le))
    refine h1.trans ?_
    calc _ ≤ size * (C₄ * (L / c₄ / B)) :=
          mul_le_mul_of_nonneg_right (mass_sq L j u hsupp) (by positivity)
      _ = _ := by ring
  simp only [quadratic_real] at hid
  have hmom (S : Finset Lattice) := row_moment (fun _ => ordinaryGrid φ L) C c₁ _ hc₁.le m u hu 0 0
    (fun x hx => hrow x (hsupp hx)) S
  have hrest := (hR 0 _ (K₁ * q ^ (m - j) * mass u) (by have := mass_nonneg u; positivity)
    hs1 hs2 hmom).2
  set rest := ∫ p in Bg.unitMomentumCube, spinFourierEnergy (formSymbol κ)
      (spinRowFourier (spinPlanarRow (fun _ => ordinaryGrid φ L) C m (ofR u))) p
  have hrest0 : 0 ≤ rest := by
    refine setIntegral_nonneg measurableSet_Icc fun x hx => ?_
    unfold spinFourierEnergy
    refine div_nonneg (sq_nonneg _) ?_
    have hbox : ∀ μ, |2 * Real.pi * x μ| ≤ Real.pi := fun μ => by
      have h1 := hx.1 μ
      have h2 := hx.2 μ
      dsimp only at h1 h2
      rw [abs_le]
      constructor <;> nlinarith [Real.pi_pos]
    exact (mul_nonneg F.lower_pos.le (latticeSymbol_nonneg _)).trans (hform.elliptic _ hbox).1
  have hplane : |W' - spinMinusSq (ofR u)| ≤ C₅ * K₁ ^ 2 * size / B := by
    have e : W' - spinMinusSq (ofR u) = -rest := by rw [hid]; ring
    rw [e, abs_neg, abs_of_nonneg hrest0]
    refine hrest.trans ?_
    calc C₅ * (K₁ * q ^ (m - j) * mass u) ^ 2 =
          C₅ * K₁ ^ 2 * ((q ^ (m - j)) ^ 2 * mass u ^ 2) := by ring
      _ ≤ C₅ * K₁ ^ 2 * (B⁻¹ * size) := by
          gcongr
          exact mass_sq L j u hsupp
      _ = _ := by ring
  have e : W - spinMinusSq (ofR u) = (W - W') + (W' - spinMinusSq (ofR u)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hWW hplane).trans (le_of_eq ?_))
  ring

/-- L3796–L3800, after the conditional variance sum and the planar remainder estimate.
The normalization premise is the rotational average of one component. -/
theorem spin_variance_normalize (n B d N X S G U V : ℝ)
    (hn : 0 < n) (hB : 0 < B) (hd : 0 ≤ d)
    (hN : N = B / n * X)
    (hX : |X - d / B * S| ≤ U) (hS : |S - G| ≤ V) :
    |N - d / n * G| ≤ B / n * U + d / n * V := by
  rw [hN]
  have he : B / n * X - d / n * G = B / n * (X - d / B * S) + d / n * (S - G) := by
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hB.le hn.le),
    abs_of_nonneg (div_nonneg hd hn.le)]
  exact add_le_add (mul_le_mul_of_nonneg_left hX (div_nonneg hB.le hn.le))
    (mul_le_mul_of_nonneg_left hS (div_nonneg hd hn.le))

/-- The final step of t.spin.variance for a single array, from the two finite-sum
estimates and the rotational identity. Its error constant is explicit. -/
theorem spin_variance_of_sums {n R : ℕ} [NeZero R] (L j : ℕ)
    (β B K₁ K₂ X S : ℝ) (s : Fin n) (c : Lattice →₀ ℂ)
    (hn : 3 ≤ n) (hB : 0 < B)
    (hInt : Integrable (fun q => ‖spinVarianceObservable (Periods.square R R) s c q‖ ^ 2)
      (torusLaw β R R n))
    (hRot : β / mobilityScale n β B *
      (∫ q, ‖spinVarianceObservable (Periods.square R R) s c q‖ ^ 2 ∂torusLaw β R R n) =
        B / n * X)
    (hSum : |X - ((n : ℝ) - 1) / B * S| ≤
      K₁ * (((L : ℝ) ^ j) ^ 2 * c.sum (fun _ a => ‖a‖ ^ 2)) / B ^ 2)
    (hPlane : |S - spinMinusSq c| ≤
      K₂ * (((L : ℝ) ^ j) ^ 2 * c.sum (fun _ a => ‖a‖ ^ 2)) / B) :
    SpinVarianceBound (R := R) L j β B ((K₁ + ((n : ℝ) - 1) * K₂) / n) s c := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hInt, ?_⟩
  have h := spin_variance_normalize _ B ((n : ℝ) - 1) _ X S (spinMinusSq c) _ _
    (by linarith) hB (by linarith) hRot hSum hPlane
  refine h.trans_eq ?_
  field_simp

/-- Transfer the scalar normalization of L3798 to the finite Gaussian sum. -/
private theorem component_bound (hRot : Bg.CondLawRotation.Stmt) {n R : ℕ} [NeZero R] (hn : 3 ≤ n)
    (L j : ℕ) {β B A' K₂ W : ℝ} (hβ0 : 0 < β) (hB0 : 0 < B) (u : Lattice →₀ ℝ) (s : Fin n)
    (hV : |(spinAmplitude n 1 β B)⁻¹ ^ 2 *
        (∫ q, ‖spinVarianceVector (Periods.square R R) u q‖ ^ 2 ∂torusLaw β R R n) -
          ((n : ℝ) - 1) / B * W| ≤ A' * spinArraySizeSq L j u / B ^ 2)
    (hSW : |W - spinMinusSq (ofR u)| ≤ K₂ * spinArraySizeSq L j u / B) :
    SpinVarianceBound (R := R) L j β B ((A' + ((n : ℝ) - 1) * K₂) / n) s (ofR u) := by
  obtain ⟨hobs, hcomp⟩ := component_moment hRot (by omega : 0 < n) β (Periods.square R R) u s
  have hexp := (spin_exponents n hn β B hβ0 hB0).2
  have hamp : spinAmplitude n 1 β B ≠ 0 := (Real.rpow_pos_of_pos (div_pos hB0 hβ0) _).ne'
  refine spin_variance_of_sums L j β B A' K₂ ((spinAmplitude n 1 β B)⁻¹ ^ 2 *
      ∫ q, ‖spinVarianceVector (Periods.square R R) u q‖ ^ 2 ∂torusLaw β R R n) W s (ofR u) hn hB0
      hobs ?_ ?_ ?_
  · rw [hcomp]
    set Z := ∫ q, ‖spinVarianceVector (Periods.square R R) u q‖ ^ 2 ∂torusLaw β R R n
    have hnn : (n : ℝ) ≠ 0 := by positivity
    calc β / mobilityScale n β B * (Z / n) =
          (β / mobilityScale n β B * spinAmplitude n 1 β B ^ 2) *
            ((spinAmplitude n 1 β B)⁻¹ ^ 2) * Z / n := by
          field_simp
      _ = _ := by rw [hexp]; ring
  · rw [size_ofR]; exact hV
  · rw [size_ofR]; exact hSW

private theorem real_cell (hS : SpinSetupExists.Stmt) (hM : LocFullPeriodMargin.Stmt)
    (hV : SpinVarianceAccumulation.Stmt) (hI : SpinVarianceImages.Stmt) (hC : SpinCommonRows.Stmt)
    (hD : SpinPlanarDecomposition.Stmt) (hR : SpinPlanarRemainder.Stmt) (hT : TraceRows.Stmt)
    (hCov : Covariance.Stmt) (hRot : Bg.CondLawRotation.Stmt) : SpinRealCell := by
  intro n hn φ hφ
  obtain ⟨Agrid, F, L₁, hL₁, hS⟩ := hS n hn φ hφ
  obtain ⟨L₂, hL₂, hV⟩ := hV n hn φ hφ F
  obtain ⟨c₁, K₁, L₃, hc₁, hK₁, hC⟩ := hC φ hφ Agrid F
  obtain ⟨cT, BT, ℓT, hcT, hBT, -, hT⟩ := hT Agrid F
  obtain ⟨C₅, hC₅, hR⟩ := hR F
  refine ⟨max (max L₁ L₂) (max L₃ (max ℓT (⌈K₁⌉₊ + 1))),
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun L _ hL hdy => ?_⟩
  have hLa : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLc : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLd : ℓT ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hLe : ⌈K₁⌉₊ + 1 ≤ L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hKL : K₁ < L := (Nat.le_ceil K₁).trans_lt (by exact_mod_cast hLe)
  have hL2 : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  obtain ⟨hreg, K, σpoly, A₀, M₀, P, D, H₀, hA₀, hM₀, hH₀, hS⟩ := hS L hLa hdy
  obtain ⟨cv, Bv, hcv, hBv, hCov⟩ := hCov Agrid F L
  refine ⟨max H₀ 2, lt_max_of_lt_left hH₀, fun H hH mStar hmS => ?_⟩
  have hH₀' : H₀ ≤ H := (le_max_left _ _).trans hH
  have hH2 : 2 ≤ H := (le_max_right _ _).trans hH
  set q : ℝ := K₁ / L
  have hq : 0 < q := div_pos hK₁ hL0
  have hq1 : q < 1 := (div_lt_one hL0).2 hKL
  obtain ⟨A', h, P₁, hA', hh, hh₀, hP₁, hV⟩ :=
    hV L hLb hdy K σpoly A₀ P D H M₀ hA₀ (1 / (2 * -Real.log q))
  obtain ⟨c₄, C₄, hc₄, hC₄, hI⟩ :=
    hI φ L hφ hL2 Agrid F (min cT cv) (max BT Bv) (lt_min hcT hcv) (lt_max_of_lt_left hBT)
  set K₂ : ℝ := C₄ * (L / c₄) + C₅ * K₁ ^ 2
  have hK₂ : 0 ≤ K₂ := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(A' + ((n : ℝ) - 1) * K₂) / n, max P₁ (h * Real.log L + 1),
    div_pos (add_pos_of_pos_of_nonneg hA' (mul_nonneg (by linarith) hK₂)) (by linarith),
    lt_max_of_lt_left hP₁, fun Pper hPper => ?_⟩
  have hPa : P₁ ≤ Pper := (le_max_left _ _).trans hPper
  have hPb : h * Real.log L + 1 ≤ Pper := (le_max_right _ _).trans hPper
  obtain ⟨b₁, hb₁, hV⟩ := hV Pper hPa
  obtain ⟨b₂, hb₂, hM⟩ := hM n L hn hL2 H hH2 mStar hmS Pper (hP₁.trans_le hPa)
  refine ⟨max (max b₁ b₂) (2 * L), lt_max_of_lt_left (lt_max_of_lt_left hb₁), ?_⟩
  intro β B j R _ hβ hB hR3 hj hrem hper u hu hsupp s
  have hB1 : b₁ ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hB2 : b₂ ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
  have hB3 : 2 * (L : ℝ) ≤ B := (le_max_right _ _).trans hB
  have hBone : 1 ≤ B := hb₁.le.trans hB1
  have hB0 : 0 < B := by linarith
  have hβ0 : 0 < β := by linarith
  -- the full periods have the margin
  have hmargin : LocMargin L (gridTop n L H β) j R R B Pper := by
    rcases hper with h1 | h1
    · exact ⟨_, hM β hβ j hj B hrem hB2 R R h1 h1⟩
    · exact h1
  obtain ⟨b, B', Y, κ, C, hset⟩ := hS H β hH₀' hβ
  have hgrid : K.grid = fun _ => ordinaryGrid φ L := hset.1
  have hform : ∀ k, IsForm F (κ k) := hset.2.2.1
  have htow : IsFreeTower (fun _ => ordinaryGrid φ L) κ C := by
    have := hset.2.2.2.1; rwa [hgrid] at this
  have hzero : κ 0 = laplaceForm := hset.2.1.2.1
  have hBj : B' j = B :=
    isRemaining_unique hn (hset.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj).2.1 hrem
  have hV := hV _ β b B' Y κ C hset j R hj (by rw [hBj]; exact hB1) hR3 (by rw [hBj]; exact hmargin)
  rw [hBj, hgrid] at hV
  obtain ⟨hmN, hmR, hV⟩ := hV
  obtain ⟨hVi, hV⟩ := hV u hu hsupp
  set m := j + ⌈h * Real.log B⌉₊
  have hjm : j ≤ m := Nat.le_add_right _ _
  -- the rows
  have hrows (a : ℝ) (ha : a ≤ cT) (Kb : ℝ) (hKb : BT ≤ Kb) (i : ℕ) (x : Lattice) :
      StarLe a (ancestor (fun _ => ordinaryGrid φ L) 0 x i)
        (predChain (fun _ => ordinaryGrid φ L) C 0 i x) Kb :=
    starLe_mono ha hKb
      (hT (fun _ => ordinaryGrid φ L) κ C (fun i => ⟨hreg, hLd, hform i⟩) htow 0 i x)
  have hker (i : ℕ) : KernelLe (fun x y => euclNorm (x - y)) (min cT cv) (C i) (max BT Bv)
      (max BT Bv) := by
    obtain ⟨-, C', -, huniq, hbound, -⟩ := hCov (ordinaryGrid φ L) hreg rfl (κ i) (hform i)
    rw [huniq _ (htow.cov i)]
    exact kernelLe_mono (fun x y => Real.sqrt_nonneg _) (min_le_right _ _) (le_max_right _ _)
      (le_max_right _ _) hbound
  have hBL : B / L ≤ (R : ℝ) / (L : ℝ) ^ m := margin_depth hL2 hR3 hBone hh.le hPb hmargin
  have hLm : (0 : ℝ) < (L : ℝ) ^ m := by positivity
  have h2R : 2 * L ^ m ≤ R := by
    have h1 : (2 : ℝ) ≤ B / L := (le_div_iff₀ hL0).2 hB3
    have h2 := (le_div_iff₀ hLm).1 (h1.trans hBL)
    exact_mod_cast h2
  -- the planar identity
  obtain ⟨hs1, hs2, -, hid⟩ := hD (fun _ => ordinaryGrid φ L) κ C Agrid F hzero htow
    (fun i => ⟨hreg, hform i⟩) cT BT hcT (hrows _ le_rfl _ le_rfl) (ofR u) (sum_ofR u hu) m
  have h0cell := zero_mem_cell (L ^ j) (by positivity)
  have hdepth : (q ^ (m - j)) ^ 2 ≤ B⁻¹ := by
    have : m - j = ⌈h * Real.log B⌉₊ := Nat.add_sub_cancel_left _ _
    rw [this]
    exact contraction_depth hq hq1 hBone hh₀
  have himages := hI κ C (fun i => ⟨hreg, hform i⟩) htow
    (hrows _ (min_le_left _ _) _ (le_max_left _ _)) hker j m R hjm hmR hR3 h2R
  have hrow : ∀ x ∈ spinDescendants (L ^ j) 0 none, StarLe c₁ 0 (fun z =>
      predChain (fun _ => ordinaryGrid φ L) C 0 m x z -
        predChain (fun _ => ordinaryGrid φ L) C 0 m 0 z) (K₁ * q ^ (m - j)) := fun x hx => by
    have h1 := (hC L hLc hKL κ C (fun i => ⟨hreg, hform i⟩) htow 0 j m x 0 hjm
      (by rw [ancestor_cell φ hLpos j hx j le_rfl, ancestor_cell φ hLpos j h0cell j le_rfl])).2
    rwa [ancestor_cell φ hLpos j hx m hjm] at h1
  exact component_bound hRot hn L j hβ0 hB0 u s hV
    (planar_part (κ m) C u hLpos hsupp hu hB0 hc₄ hC₄ hC₅ hK₁ hc₁ hq himages hBL hrow hs1 hs2 hid
      (hR (κ m) (hform m)) (hform m) hdepth)

/-! ### Complex arrays on any lifted square -/

private theorem observable_split {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G) (s : Fin n)
    (c : Lattice →₀ ℂ) (q : Config G n) : ‖spinVarianceObservable T s c q‖ ^ 2 =
      ‖spinVarianceObservable T s (ofR (reC c)) q‖ ^ 2 +
        ‖spinVarianceObservable T s (ofR (imC c)) q‖ ^ 2 := by
  have hr (u : Lattice →₀ ℝ) :
      spinVarianceObservable T s (ofR u) q = ((spinVarianceVector T u q s : ℝ) : ℂ) := by
    rw [vector_apply, spinVarianceObservable, ofR, Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum]
  have h : spinVarianceObservable T s c q = spinVarianceObservable T s (ofR (reC c)) q +
      Complex.I * spinVarianceObservable T s (ofR (imC c)) q := by
    conv_lhs => rw [split c]
    unfold spinVarianceObservable
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_smul_index (by simp),
      Finsupp.mul_sum]
    congr 1
    exact Finsupp.sum_congr fun x _ => by ring
  rw [h, hr, hr, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

private theorem size_split (c : Lattice →₀ ℂ) : c.sum (fun _ a => ‖a‖ ^ 2) =
    (ofR (reC c)).sum (fun _ a => ‖a‖ ^ 2) + (ofR (imC c)).sum (fun _ a => ‖a‖ ^ 2) := by
  have h (f : ℂ → ℝ) (hf : f 0 = 0) : (ofR (c.mapRange f hf)).sum (fun _ a => ‖a‖ ^ 2) =
      c.sum fun _ a => f a ^ 2 := by
    rw [ofR, Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
    simp
  rw [reC, imC, h, h, Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem bound_split (hF : SpinMinusIntegrable.Stmt) {n R : ℕ} [NeZero R]
    (L j : ℕ) (β B A : ℝ)
    (s : Fin n) (c : Lattice →₀ ℂ) (hc : c.sum (fun _ a => a) = 0)
    (h₁ : SpinVarianceBound (R := R) L j β B A s (ofR (reC c)))
    (h₂ : SpinVarianceBound (R := R) L j β B A s (ofR (imC c))) :
    SpinVarianceBound (R := R) L j β B A s c := by
  unfold SpinVarianceBound at *
  dsimp only at *
  obtain ⟨i₁, b₁⟩ := h₁
  obtain ⟨i₂, b₂⟩ := h₂
  simp_rw [observable_split _ s c]
  refine ⟨i₁.add i₂, ?_⟩
  rw [integral_add i₁ i₂, spinMinusSq_split hF c hc, size_split]
  set x₁ := ∫ q, ‖spinVarianceObservable (Periods.square R R) s (ofR (reC c)) q‖ ^ 2
    ∂torusLaw β R R n
  set x₂ := ∫ q, ‖spinVarianceObservable (Periods.square R R) s (ofR (imC c)) q‖ ^ 2
    ∂torusLaw β R R n
  have e : β / mobilityScale n β B * (x₁ + x₂) - ((n : ℝ) - 1) / n *
      (spinMinusSq (ofR (reC c)) + spinMinusSq (ofR (imC c))) =
      (β / mobilityScale n β B * x₁ - ((n : ℝ) - 1) / n * spinMinusSq (ofR (reC c))) +
      (β / mobilityScale n β B * x₂ - ((n : ℝ) - 1) / n * spinMinusSq (ofR (imC c))) := by ring
  rw [e, mul_add]
  exact (abs_add_le _ _).trans (add_le_add b₁ b₂)

/-- t.spin.variance, L3652–L3659 and L3785–L3802, from the named variance inputs. -/
theorem spin_variance_assembly (hS : SpinSetupExists.Stmt) (hM : LocFullPeriodMargin.Stmt)
    (hV : SpinVarianceAccumulation.Stmt) (hI : SpinVarianceImages.Stmt) (hC : SpinCommonRows.Stmt)
    (hD : SpinPlanarDecomposition.Stmt) (hR : SpinPlanarRemainder.Stmt)
    (hF : SpinMinusIntegrable.Stmt) (hT : TraceRows.Stmt)
    (hCov : Covariance.Stmt) (hRot : Bg.CondLawRotation.Stmt) : SpinVariance.Stmt := by
  intro n hn φ hφ
  obtain ⟨L₀, hL₀, h⟩ := real_cell hS hM hV hI hC hD hR hT hCov hRot n hn φ hφ
  refine ⟨L₀, hL₀, fun L _ hL hdy => ?_⟩
  obtain ⟨H₀, hH₀, h⟩ := h L hL hdy
  refine ⟨H₀, hH₀, fun H hH mStar hm => ?_⟩
  obtain ⟨A, P₀, hA, hP₀, h⟩ := h H hH mStar hm
  refine ⟨A, P₀, hA, hP₀, fun Pper hP => ?_⟩
  obtain ⟨b₀, hb₀, h⟩ := h Pper hP
  refine ⟨b₀, hb₀, ?_⟩
  intro β B j R _ hβ hB hR3 hj hrem hper o c hc hsupp s
  have h := h β B j R hβ hB hR3 hj hrem hper
  refine bound_translate (by omega) L j β B A s o c ?_
  have hc' : (shift o c).sum (fun _ a => a) = 0 := by rw [shift_sum]; exact hc
  have hsupp' := shift_support o c _ hsupp
  refine bound_split hF L j β B A s _ hc' (h _ (sum_reC _ hc') ?_ s) (h _ (sum_imC _ hc') ?_ s)
  · exact Finsupp.support_mapRange.trans hsupp'
  · exact Finsupp.support_mapRange.trans hsupp'

end
end SigmaModel
