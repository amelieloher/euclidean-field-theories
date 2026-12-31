module

public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Proofs.S9.Moment.Estimate
import Phi44.Proofs.S9.Moment.Distance
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite-set and torus exponential bounds in Lemma 9.1, paper lines 2723 and 2739. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Moment

variable {X : Type} [DecidableEq X]

private noncomputable def spinMeasure (e : Fin 4 → X ≃ X) (U : Finset X)
    (g : ℝ) (D : SiteData X) (η : X → ℝ) : Measure (U → ℝ) :=
  volume.tilted fun z => -energy e U g D (extendSpins U η z)

private theorem exp_bound (e : Fin 4 → X ≃ X) (U V : Finset X) (hV : V ⊆ U)
    {g L : ℝ} (hg : 0 < g) (hL : 0 ≤ L) (D : SiteData X) (η : X → ℝ)
    (hD : ∀ x, |D.mass x| ≤ L - 2 ∧ |D.field x| ≤ L)
    (hb : ∀ x k, D.bond x k ∈ Set.Icc (0 : ℝ) 1)
    (hlaws : ∀ D', IsProbabilityMeasure (spinMeasure e U g D' η) ∧
      ∀ x n, Integrable (fun z => extendSpins U η z x ^ n) (spinMeasure e U g D' η))
    (u : X → ℝ)
    (hu : ∀ x ∈ U, recurrenceConstant g L + 1 / 16 * ∑ k, (u (e k x) + u ((e k).symm x)) ≤ u x)
    (hExt : ∀ x ∈ U, ∀ k, (e k x ∉ U → η (e k x) ^ 2 ≤ u (e k x)) ∧
      ((e k).symm x ∉ U → η ((e k).symm x) ^ 2 ≤ u ((e k).symm x))) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (∑ y ∈ V, extendSpins U η z y ^ 2)) ∂spinMeasure e U g D η ≤
      ENNReal.ofReal (Real.exp (∑ y ∈ V, u y)) := by
  let D' : SiteData X := { D with mass := fun x => D.mass x - if x ∈ V then 2 else 0 }
  let μ' := spinMeasure e U g D' η
  let m (x : X) := ∫ z, extendSpins U η z x ^ 2 ∂μ'
  have hD' (x : X) : |D'.mass x| ≤ L ∧ |D'.field x| ≤ L := by
    refine ⟨?_, (hD x).2⟩
    change |D.mass x - (if x ∈ V then 2 else 0)| ≤ L
    refine (abs_sub _ _).trans ?_
    have h := (hD x).1
    split_ifs <;> simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_zero] <;> linarith
  have hm (x : X) (hx : x ∈ U) :
      m x ≤ recurrenceConstant g L + 1 / 16 * ∑ k, (m (e k x) + m ((e k).symm x)) :=
    second_moment_recurrence e U hg hL D' η hD' hb μ' rfl (hlaws D').1 (hlaws D').2 ⟨x, hx⟩
  let : IsProbabilityMeasure μ' := (hlaws D').1
  have hmExt (x : X) (hx : x ∉ U) : m x = η x ^ 2 := by
    simp only [m, extendSpins, hx, dite_false, integral_const, probReal_univ, one_smul]
  have hs := le_supersolution e U _ m u hm hu fun x hx k => by
    obtain ⟨h, h'⟩ := hExt x hx k
    exact ⟨fun hk => (hmExt _ hk).trans_le (h hk), fun hk => (hmExt _ hk).trans_le (h' hk)⟩
  let S (z : U → ℝ) := ∑ y ∈ V, extendSpins U η z y ^ 2
  have hS : Measurable S := Finset.measurable_sum _ fun y _ =>
    (continuous_extendSpins U η y).measurable.pow_const _
  refine exp_sum_le_of_lowered (fun z => energy_lower_mass e U V hV g D _) hS
    (fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hlaws D).1 (hlaws D').1
    (integrable_finsetSum _ fun y _ => (hlaws D').2 y 2) ?_
  change ∫ z, (∑ y ∈ V, extendSpins U η z y ^ 2) ∂μ' ≤ _
  rw [integral_finsetSum _ (fun y _ => (hlaws D').2 y 2)]
  exact Finset.sum_le_sum fun y hy => hs y (hV hy)

private theorem latticeLaw_map (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (U : Finset Site) (D : SiteData Site) (η : Field) :
    (spinMeasure latticeStep U g D η).map (extendSpins U η) = dataSpecification g D U η := by
  let w := dataWeight g D U η
  let Z := ∫⁻ z, w z
  have hp := ((h g hg).1 D U η).1.measure_univ
  have he : extendSpins U η = fun z => glue U z η := rfl
  rw [dataSpecification, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_glue U η) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hp
  change Z⁻¹ * Z = 1 at hp
  have hZ0 : Z ≠ 0 := by intro hz; simp [hz] at hp
  have hZt : Z ≠ ⊤ := by intro hz; simp [hz] at hp
  have hw : w = fun z => ENNReal.ofReal (Real.exp (-energy latticeStep U g D (extendSpins U η z))) := by
    funext z
    rw [energy_lattice]
    rfl
  have hH := Real.measurable_exp.comp (continuous_energy latticeStep U g D η).measurable.neg
  have hi : Integrable (fun z => Real.exp (-energy latticeStep U g D (extendSpins U η z))) := by
    refine ⟨hH.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ => Real.exp_nonneg _)).2 ?_⟩
    rw [← hw]
    exact lt_top_iff_ne_top.mpr hZt
  rw [spinMeasure, tilted_eq_inv_smul hi (integral_exp_pos hi), ← hw,
    Measure.map_smul _ (he ▸ (measurable_glue U η).aemeasurable), he]
  rfl

private theorem powers_of_monomials {Y : Type} [MeasurableSpace (Y → ℝ)]
    {μ : Measure (Y → ℝ)} (h : ∀ n : ℕ, ∀ xs : Fin n → Y,
      Integrable (fun φ => ∏ i, φ (xs i)) μ) (y : Y) (n : ℕ) :
    Integrable (fun φ => φ y ^ n) μ := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h n (fun _ => y)

private theorem probability_and_powers_of_map {Ω Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace (Y → ℝ)]
    (μ : Measure Ω) (f : Ω → (Y → ℝ)) (hf : Measurable f)
    (hy : ∀ y, Measurable fun z : Y → ℝ => z y)
    (hp : IsProbabilityMeasure (μ.map f))
    (hm : ∀ (n : ℕ) (xs : Fin n → Y), Integrable (fun φ => ∏ i, φ (xs i)) (μ.map f)) :
    IsProbabilityMeasure μ ∧ ∀ y n, Integrable (fun z => f z y ^ n) μ := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mp hp, fun y n => ?_⟩
  exact (integrable_map_measure ((hy y).pow_const n).aestronglyMeasurable hf.aemeasurable).mp
    (powers_of_monomials hm y n)

private theorem lattice_super (U : Finset Site) (ρ C : ℝ) (x : Site) :
    let u (y : Site) := 2 * C + ρ ^ 2 * (2⁻¹ : ℝ) ^ distToExterior U y
    C + 1 / 16 * ∑ k, (u (latticeStep k x) + u ((latticeStep k).symm x)) ≤ u x := by
  intro u
  have hh (k : Fin 4) :
      u (latticeStep k x) + u ((latticeStep k).symm x) ≤
        4 * C + 4 * (ρ ^ 2 * (2⁻¹ : ℝ) ^ distToExterior U x) := by
    obtain ⟨h, h'⟩ := boundary_decay_step U x k
    have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg ρ)
    have h₂ := mul_le_mul_of_nonneg_left h' (sq_nonneg ρ)
    dsimp only [u]
    linarith only [h₁, h₂]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hh k
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  change C + 1 / 16 * _ ≤ 2 * C + _
  linarith only [hs]

theorem lattice_bound (h : DataGibbsIsProbability.Stmt) {g L : ℝ} (hg : 0 < g) (hL : 0 ≤ L)
    (D : SiteData Site) (hD : ∀ x, |D.mass x| ≤ L - 2 ∧ |D.field x| ≤ L)
    (hb : ∀ x k, D.bond x k ∈ Set.Icc (0 : ℝ) 1)
    (U V : Finset Site) (hV : V ⊆ U) (ρ : ℝ) (η : Field) (hη : ExteriorBoundedBy U η ρ) :
    IsProbabilityMeasure (dataSpecification g D U η) ∧
    ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ y ∈ V, φ y ^ 2)) ∂dataSpecification g D U η ≤
      ENNReal.ofReal (Real.exp (2 * recurrenceConstant g L * V.card +
        ρ ^ 2 * ∑ y ∈ V, (2⁻¹ : ℝ) ^ distToExterior U y)) := by
  refine ⟨((h g hg).1 D U η).1, ?_⟩
  have he : Measurable (extendSpins U η) := measurable_glue U η
  have hlaws (D' : SiteData Site) := by
    have hh := (h g hg).1 D' U η
    rw [← latticeLaw_map h hg] at hh
    exact probability_and_powers_of_map _ _ he measurable_pi_apply hh.1 hh.2
  let C := recurrenceConstant g L
  let u (x : Site) := 2 * C + ρ ^ 2 * (2⁻¹ : ℝ) ^ distToExterior U x
  have hout (x : Site) (hx : IsExteriorNeighbour U x) : η x ^ 2 ≤ u x := by
    have hh := hη x hx
    have hh' : η x ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs (η x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    have hn : 0 ≤ C := recurrenceConstant_nonneg hg
    dsimp only [u]
    rw [distExterior_eq_zero hx.1, pow_zero, mul_one]
    linarith only [hh', hn]
  have hExt (x : Site) (hx : x ∈ U) (k : Fin 4) :
      (latticeStep k x ∉ U → η (latticeStep k x) ^ 2 ≤ u (latticeStep k x)) ∧
      ((latticeStep k).symm x ∉ U → η ((latticeStep k).symm x) ^ 2 ≤ u ((latticeStep k).symm x)) := by
    refine ⟨fun hy => hout _ ⟨hy, k, Or.inr ?_⟩, fun hy => hout _ ⟨hy, k, Or.inl ?_⟩⟩
    · simpa only [latticeStep, Equiv.coe_fn_mk, add_sub_cancel_right] using hx
    · simpa only [latticeStep, Equiv.symm_mk, Equiv.coe_fn_mk, sub_add_cancel] using hx
  have hh := exp_bound latticeStep U V hV hg hL D η hD hb hlaws u
    (fun x _ => lattice_super U ρ C x) hExt
  simp only [u, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (V.card : ℝ),
    ← Finset.mul_sum] at hh
  have hm : Measurable (fun φ : Field => ENNReal.ofReal (Real.exp (∑ y ∈ V, φ y ^ 2))) := by
    fun_prop
  rw [← latticeLaw_map h hg, lintegral_map hm he]
  exact hh

private noncomputable def torusEquiv (N : ℕ) [NeZero N] :
    (↥(Finset.univ : Finset (TorusSite N)) → ℝ) ≃ᵐ TorusField N :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.subtypeUnivEquiv Finset.mem_univ)

private theorem torusEquiv_apply (N : ℕ) [NeZero N]
    (z : ↥(Finset.univ : Finset (TorusSite N)) → ℝ) :
    torusEquiv N z = extendSpins Finset.univ 0 z := by
  funext x
  simp only [torusEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.subtypeUnivEquiv_symm_apply, extendSpins, Finset.mem_univ, dite_true]

private theorem torusLaw_map (N : ℕ) [NeZero N] (g : ℝ) (D : SiteData (TorusSite N)) :
    (spinMeasure (torusStep N) Finset.univ g D 0).map (extendSpins Finset.univ 0) =
      dataTorusGibbs N g D := by
  let e := torusEquiv N
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : TorusSite N => ℝ)
      (Equiv.subtypeUnivEquiv Finset.mem_univ)
  let f (z : TorusField N) := -dataTorusEnergy N g D z
  have heq : ∀ z, f (e z) = -energy (torusStep N) Finset.univ g D (extendSpins Finset.univ 0 z) :=
    fun z => by rw [torusEquiv_apply N z, energy_torus]
  have hmap : extendSpins (Finset.univ : Finset (TorusSite N)) 0 = e := by
    funext z
    exact (torusEquiv_apply N z).symm
  rw [hmap]
  ext s hs
  rw [Measure.map_apply e.measurable hs, spinMeasure, dataTorusGibbs,
    tilted_apply_eq_ofReal_integral' _ (e.measurable hs), tilted_apply_eq_ofReal_integral' _ hs]
  simp_rw [← heq]
  rw [he.integral_comp' (fun z => Real.exp (f z))]
  congr 1
  exact he.setIntegral_preimage_emb e.measurableEmbedding
    (fun z => Real.exp (f z) / (∫ w, Real.exp (f w))) s

theorem torus_bound (h : DataGibbsIsProbability.Stmt) {g L : ℝ} (hg : 0 < g) (hL : 0 ≤ L)
    (N : ℕ) [NeZero N] (D : SiteData (TorusSite N))
    (hD : ∀ x, |D.mass x| ≤ L - 2 ∧ |D.field x| ≤ L)
    (hb : ∀ x k, D.bond x k ∈ Set.Icc (0 : ℝ) 1) (V : Finset (TorusSite N)) :
    IsProbabilityMeasure (dataTorusGibbs N g D) ∧
      ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ y ∈ V, φ y ^ 2)) ∂dataTorusGibbs N g D ≤
        ENNReal.ofReal (Real.exp (2 * recurrenceConstant g L * V.card)) := by
  refine ⟨((h g hg).2.1 N D).1, ?_⟩
  have he : Measurable (extendSpins (Finset.univ : Finset (TorusSite N)) 0) :=
    Measurable.of_eval fun x => (continuous_extendSpins _ _ x).measurable
  have hlaws (D' : SiteData (TorusSite N)) := by
    have hh := (h g hg).2.1 N D'
    rw [← torusLaw_map] at hh
    exact probability_and_powers_of_map _ _ he measurable_pi_apply hh.1 hh.2
  let C := recurrenceConstant g L
  have hh := exp_bound (torusStep N) Finset.univ V (Finset.subset_univ _) hg hL D 0 hD hb hlaws
    (fun _ => 2 * C) (fun _ _ => by
      norm_num [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      change C + _ ≤ _
      ring_nf
      exact le_rfl) (fun _ _ _ => by simp)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm (V.card : ℝ)] at hh
  have hm : Measurable (fun φ : TorusField N => ENNReal.ofReal (Real.exp (∑ y ∈ V, φ y ^ 2))) := by
    fun_prop
  rw [← torusLaw_map N g D, lintegral_map hm he]
  exact hh

theorem compact_parameter_bound (Ω : Set (ℝ × ℝ)) (hΩ : IsCompact Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ Ω, |p.1| ≤ L - 2 ∧ |p.2| ≤ L := by
  have hc : Continuous (fun p : ℝ × ℝ => max |p.1| |p.2|) :=
    continuous_fst.abs.max continuous_snd.abs
  obtain ⟨b, hb⟩ := hΩ.bddAbove_image hc.continuousOn
  refine ⟨max b 0 + 2, by positivity, fun p hp => ?_⟩
  have hh : max |p.1| |p.2| ≤ b := hb ⟨p, hp, rfl⟩
  have h₁ := (le_max_left |p.1| |p.2|).trans (hh.trans (le_max_left b 0))
  have h₂ := (le_max_right |p.1| |p.2|).trans (hh.trans (le_max_left b 0))
  constructor <;> linarith

end Phi44.Proofs.Moment
