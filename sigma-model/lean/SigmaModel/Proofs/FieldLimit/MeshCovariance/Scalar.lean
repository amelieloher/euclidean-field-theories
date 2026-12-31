module

public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Past
public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Family
public import SigmaModel.Proofs.Field.Reverse.Limit
public import Mathlib.Probability.CondVar
public import SigmaModel.Proofs.Process.Path.FellerPath

/-! # Scalar mesh transition estimates (L8205–L8234).

A scalar test evaluated at its stopped endpoint has a uniform fourth moment
and a conditional variance with a quadratic time-step remainder. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

open Bg FieldReverse

variable {n R : ℕ} [NeZero R] {β : ℝ}
local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "π" => torusLaw β R R n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

variable [IsProbabilityMeasure (torusLaw β R R n)]

/-- Transition data for the stationary microscopic diffusion. -/
structure TransitionData (n R : ℕ) [NeZero R] (β : ℝ)
    [IsProbabilityMeasure (torusLaw β R R n)] where
  hn : 3 ≤ n
  hR : 3 ≤ R
  hβ : 0 < β
  V : (Site R R → Amb n) → ℝ
  Q : ℝ≥0 → C((Config (Site R R) n), ℝ) →L[ℝ] C((Config (Site R R) n), ℝ)
  K : ℝ≥0 → Kernel (Config (Site R R) n) (Config (Site R R) n)
  markov : ∀ t, IsMarkovKernel (K t)
  K_agree : ∀ t f x, Q t f x = ∫ y, f y ∂K t x
  smooth : Smooth V
  feller : IsProcessFeller Q
  agree : ∀ (t : ℝ≥0) f,
    heat (torusLaw β R R n) t (continuousToL2 (torusLaw β R R n) f) =
      continuousToL2 (torusLaw β R R n) (Q t f)
  gen : ∀ (F : (Site R R → Amb n) → ℝ) (hF : Smooth F) (b : C((Config (Site R R) n), ℝ)),
    (∀ x, b x = spinDiffusionGen V F (ambientConfig x)) →
    HasProcessGenerator (fun t => (heat (torusLaw β R R n) t).restrictScalars ℝ)
      (continuousToL2 (torusLaw β R R n) (onSpins F hF.continuous))
      (continuousToL2 (torusLaw β R R n) b)

/-- Supply transition data from the proved heat semigroup and Feller kernel. -/
theorem transitionData_nonempty (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) :
    Nonempty (TransitionData n R β) := by
  obtain ⟨V, Q, hV, hF, hQ, hgen⟩ := exists_torus_transition hn hR hβ
  obtain ⟨K, hK, -, -, hagree⟩ := FellerKernel.proof Q hF
  exact ⟨⟨hn, hR, hβ, V, Q, K, hK, hagree, hV, hF, hQ, hgen⟩⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}

/-- Natural observation sigma-algebra of a deterministic microscopic time. -/
abbrev past (q : ℝ≥0 → Ω → State) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (q u) inferInstance

omit [IsProbabilityMeasure π] [IsProbabilityMeasure P] in
theorem past_le (hq : IsLangevin β R P q) (s : ℝ≥0) : past q s ≤ mΩ :=
  iSup₂_le fun u _ => (hq.measurable u).comap_le

omit [NeZero R] mΩ in
theorem measurable_past (q : ℝ≥0 → Ω → State) {s u : ℝ≥0} (hu : u ≤ s) :
    @Measurable Ω State (past q s) _ (q u) :=
  measurable_iff_comap_le.mpr (le_iSup₂ (f := fun u (_ : u ≤ s) =>
    MeasurableSpace.comap (q u) inferInstance) u hu)

variable (D : TransitionData n R β)

abbrev smoothTest (F : Ambient → ℝ) (hF : Smooth F) : C(State, ℝ) :=
  onSpins F hF.continuous

private def drift (F : Ambient → ℝ) (hF : Smooth F) : C(State, ℝ) :=
  smoothTest (spinDiffusionGen D.V F) (generator_smooth D.smooth hF)

private theorem first_bound (F : Ambient → ℝ) (hF : Smooth F) (h : ℝ≥0) :
    ‖D.Q h (smoothTest F hF) - smoothTest F hF‖ ≤ (h : ℝ) * ‖drift D F hF‖ :=
  transition_first_bound D.hn D.hR D.hβ D.feller D.agree _ _
    (D.gen F hF _ fun _ => rfl) h

private theorem second_bound (F : Ambient → ℝ) (hF : Smooth F) (h : ℝ≥0) :
    ‖D.Q h (smoothTest F hF) - smoothTest F hF - (h : ℝ) • drift D F hF‖ ≤
      (h : ℝ) ^ 2 * ‖drift D (spinDiffusionGen D.V F) (generator_smooth D.smooth hF)‖ :=
  transition_second_bound D.hn D.hR D.hβ D.feller D.agree _ _ _
    (D.gen F hF _ fun _ => rfl)
    (D.gen _ (generator_smooth D.smooth hF) _ fun _ => rfl) h

private theorem family_norm (F : ℝ × Ambient → ℝ) (hF : Smooth F) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T,
      let f := fun v => F (t, v)
      let hf : Smooth f := hF.comp (contDiff_const.prodMk contDiff_id)
      ‖smoothTest f hf‖ ≤ C ∧ ‖drift D f hf‖ ≤ C ∧
        ‖drift D (spinDiffusionGen D.V f) (generator_smooth D.smooth hf)‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := family_bounds D.smooth hF isCompact_Icc
  refine ⟨C, hC, fun t ht => ?_⟩
  exact ⟨(ContinuousMap.norm_le _ hC).mpr fun x => (h t ht x).1,
    (ContinuousMap.norm_le _ hC).mpr fun x => (h t ht x).2.1,
    (ContinuousMap.norm_le _ hC).mpr fun x => (h t ht x).2.2⟩

private theorem variance_error (F : Ambient → ℝ) (hF : Smooth F) (h : ℝ≥0)
    (C : ℝ) (hC : 0 ≤ C)
    (h0 : ‖smoothTest F hF‖ ≤ C) (h1 : ‖drift D F hF‖ ≤ C)
    (h2 : ‖drift D (spinDiffusionGen D.V F) (generator_smooth D.smooth hF)‖ ≤ C)
    (h3 : ‖drift D (spinDiffusionGen D.V (fun v => F v ^ 2))
      (generator_smooth D.smooth (hF.pow 2))‖ ≤ C) (x : State) :
    |D.Q h (smoothTest (fun v => F v ^ 2) (hF.pow 2)) x -
      (D.Q h (smoothTest F hF) x) ^ 2 -
        2 * (h : ℝ) * rotationEnergy F (ambient x)| ≤
      (C + 3 * C ^ 2) * (h : ℝ) ^ 2 := by
  let f := smoothTest F hF
  let b := drift D F hF
  let f2 := smoothTest (fun v => F v ^ 2) (hF.pow 2)
  let b2 := drift D (fun v => F v ^ 2) (hF.pow 2)
  have hA := ((D.Q h f - f).norm_coe_le_norm x).trans
    ((first_bound D F hF h).trans (mul_le_mul_of_nonneg_left h1 h.2))
  have hB := ((D.Q h f - f - (h : ℝ) • b).norm_coe_le_norm x).trans
    ((second_bound D F hF h).trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hD := ((D.Q h f2 - f2 - (h : ℝ) • b2).norm_coe_le_norm x).trans
    ((second_bound D (fun v => F v ^ 2) (hF.pow 2) h).trans
      (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have hf := (f.norm_coe_le_norm x).trans h0
  have hb2 : b2 x = 2 * f x * b x + 2 * rotationEnergy F (ambient x) := by
    have he := generator_power (V := D.V) hF (ambient x) 0 2
    change spinDiffusionGen D.V (fun v => F v ^ 2) (ambient x) = _
    norm_num at he
    exact he
  have heq : D.Q h f2 x - (D.Q h f x) ^ 2 -
      2 * (h : ℝ) * rotationEnergy F (ambient x) =
      (D.Q h f2 x - f2 x - (h : ℝ) * b2 x) -
        2 * f x * (D.Q h f x - f x - (h : ℝ) * b x) -
        (D.Q h f x - f x) ^ 2 := by
    rw [hb2]
    have : f2 x = f x ^ 2 := rfl
    rw [this]
    ring
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Real.norm_eq_abs] at hA hB hD hf
  change |D.Q h f2 x - (D.Q h f x) ^ 2 - _| ≤ _
  rw [heq]
  have hprod : |2 * f x * (D.Q h f x - f x - (h : ℝ) * b x)| ≤
      2 * C * ((h : ℝ) ^ 2 * C) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
  have hsq : |(D.Q h f x - f x) ^ 2| ≤ ((h : ℝ) * C) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hA _
  calc
    _ ≤ |D.Q h f2 x - f2 x - (h : ℝ) * b2 x| +
        |2 * f x * (D.Q h f x - f x - (h : ℝ) * b x)| +
        |(D.Q h f x - f x) ^ 2| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (h : ℝ) ^ 2 * C + 2 * C * ((h : ℝ) ^ 2 * C) + ((h : ℝ) * C) ^ 2 :=
      add_le_add (add_le_add hD hprod) hsq
    _ = _ := by ring

/-- Conditioning a centered endpoint variance gives the transition variance. -/
theorem conditional_variance (hq : IsLangevin β R P q) (g : C(State, ℝ))
    (s h : ℝ≥0) :
    condExp (past q s) P (fun o => (g (q (s + h) o) - D.Q h g (q s o)) ^ 2)
      =ᵐ[P] fun o => D.Q h (g ^ 2) (q s o) - (D.Q h g (q s o)) ^ 2 := by
  let _ : ∀ t, IsMarkovKernel (D.K t) := D.markov
  have ha := observation_condExp D.hn D.hR D.hβ hq D.feller D.agree
    (K := D.K) (by exact D.K_agree) s h g
  have hb := observation_condExp D.hn D.hR D.hβ hq D.feller D.agree
    (K := D.K) (by exact D.K_agree) s h (g ^ 2)
  let f := fun o => g (q (s + h) o)
  have hf : MemLp f 2 P := MemLp.of_bound
    (g.continuous.measurable.comp (hq.measurable _)).aestronglyMeasurable ‖g‖
    (.of_forall fun _ => g.norm_coe_le_norm _)
  have he := ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp (past_le hq s) hf
  have hc : (fun o => (g (q (s + h) o) - D.Q h g (q s o)) ^ 2) =ᵐ[P]
      (f - condExp (past q s) P f) ^ 2 := by
    filter_upwards [ha] with o ho
    simp [f, ho]
  refine (condExp_congr_ae hc).trans (he.trans ?_)
  filter_upwards [ha, hb] with o ho ho'
  have hpow : f ^ 2 = fun o => (g ^ 2) (q (s + h) o) := rfl
  rw [hpow]
  exact congrArg₂ (fun x y : ℝ => x - y ^ 2) ho' ho

/-- Transition conditional mean on the full past. -/
theorem conditional_smoothTest (hq : IsLangevin β R P q) (g : C(State, ℝ)) (s h : ℝ≥0) :
    condExp (past q s) P (fun o => g (q (s + h) o)) =ᵐ[P] fun o => D.Q h g (q s o) := by
  let _ : ∀ t, IsMarkovKernel (D.K t) := D.markov
  exact observation_condExp D.hn D.hR D.hβ hq D.feller D.agree D.K_agree s h g

/-- Rotation energy of a jointly smooth scalar family. -/
theorem energy_family_smooth (F : ℝ × Ambient → ℝ) (hF : Smooth F) :
    Smooth (fun z : ℝ × Ambient => rotationEnergy (fun v => F (z.1, v)) z.2) := by
  unfold rotationEnergy
  exact ContDiff.sum fun x _ => ContDiff.sum fun a _ =>
    (rotation_family_smooth hF x (planeGenerator a)).pow 2

private theorem centered_fourth (hq : IsLangevin β R P q)
    (F : Ambient → ℝ) (hF : Smooth F) (s h : ℝ≥0) (hh : h ≤ 1)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h1 : ‖drift D F hF‖ ≤ C)
    (h2 : ∀ x : State, |rotationEnergy F (ambient x)| ≤ C)
    (hraw : (∫ o, (F (ambient (q (s + h) o)) - F (ambient (q s o))) ^ 4 ∂P) ≤
      B * (h : ℝ) ^ 2 * (∫ x : State, rotationEnergy F (ambient x) ^ 2 ∂π)) :
    (∫ o, (F (ambient (q (s + h) o)) - D.Q h (smoothTest F hF) (q s o)) ^ 4 ∂P) ≤
      (8 * (B * C ^ 2 + C ^ 4)) * (h : ℝ) ^ 2 := by
  let g := smoothTest F hF
  let a := fun o => g (q (s + h) o) - g (q s o)
  let b := fun o => g (q s o) - D.Q h g (q s o)
  have ha : MemLp a 4 P := MemLp.of_bound
    ((g.continuous.measurable.comp (hq.measurable _)).sub
      (g.continuous.measurable.comp (hq.measurable _))).aestronglyMeasurable (2 * ‖g‖)
    (.of_forall fun o => by
      calc
        ‖a o‖ ≤ ‖g (q (s + h) o)‖ + ‖g (q s o)‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
        _ = _ := by ring)
  have hb (o) : |b o| ≤ (h : ℝ) * C := by
    rw [abs_sub_comm]
    exact ((D.Q h g - g).norm_coe_le_norm (q s o)).trans
      ((first_bound D F hF h).trans (mul_le_mul_of_nonneg_left h1 h.2))
  have henergy : ∫ x : State, rotationEnergy F (ambient x) ^ 2 ∂π ≤ C ^ 2 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_const (C ^ 2)) (.of_forall fun x => ?_)).trans_eq (by simp)
    have he := pow_le_pow_left₀ (abs_nonneg _) (h2 x) 2
    rwa [sq_abs] at he
  have hA : (∫ o, a o ^ 4 ∂P) ≤ B * (h : ℝ) ^ 2 * C ^ 2 :=
    hraw.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
  have hpoint (o) : (a o + b o) ^ 4 ≤ 8 * (a o ^ 4 + ((h : ℝ) * C) ^ 4) := by
    have hbb := pow_le_pow_left₀ (abs_nonneg _) (hb o) 4
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ b o ^ 4)] at hbb
    have he : (a o + b o) ^ 4 ≤ 8 * (a o ^ 4 + b o ^ 4) := by
      nlinarith [mul_nonneg (sq_nonneg (a o - b o))
        (show 0 ≤ 5 * (a o + b o) ^ 2 + 2 * a o ^ 2 + 2 * b o ^ 2 by positivity)]
    linarith
  have hi : Integrable (fun o => a o ^ 4) P := by
    apply (ha.integrable_norm_pow' (p := 4)).congr
    exact .of_forall fun o => by
      simp only [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (show 0 ≤ a o ^ 4 by positivity)]
  have heq (o) : F (ambient (q (s + h) o)) - D.Q h (smoothTest F hF) (q s o) =
      a o + b o := by
    change g (q (s + h) o) - D.Q h g (q s o) = _
    dsimp [a, b]
    ring
  simp_rw [heq]
  calc
    _ ≤ ∫ o, 8 * (a o ^ 4 + ((h : ℝ) * C) ^ 4) ∂P :=
      integral_mono_of_nonneg (.of_forall fun _ => by positivity)
        ((hi.add (integrable_const _)).const_mul _) (.of_forall hpoint)
    _ = 8 * ((∫ o, a o ^ 4 ∂P) + ((h : ℝ) * C) ^ 4) := by
      rw [integral_const_mul, integral_add hi (integrable_const _)]
      simp
    _ ≤ _ := by
      have hh' : (h : ℝ) ^ 4 ≤ (h : ℝ) ^ 2 := by
        exact pow_le_pow_of_le_one h.2 (by exact_mod_cast hh) (by norm_num)
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hh' (pow_nonneg hC 4)]

/-- Uniform stopped-endpoint estimates on a compact time window. The time
argument of the smooth test is frozen at the observation endpoint. -/
theorem scalar_estimates (hq : IsLangevin β R P q)
    (F : ℝ × Ambient → ℝ) (hF : Smooth F) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T,
      (∀ x : State, |rotationEnergy (fun v => F (t, v)) (ambient x)| ≤ C) ∧
      ∀ s h : ℝ≥0, h ≤ 1 →
      let g := smoothTest (fun v => F (t, v)) (hF.comp (contDiff_const.prodMk contDiff_id))
      let X := fun o => g (q (s + h) o) - D.Q h g (q s o)
      MemLp X 4 P ∧ (∫ o, X o ^ 4 ∂P) ≤ C * (h : ℝ) ^ 2 ∧
      ∀ᵐ o ∂P, |condExp (past q s) P (fun o => X o ^ 2) o -
        2 * (h : ℝ) * rotationEnergy (fun v => F (t, v)) (ambient (q s o))| ≤
          C * (h : ℝ) ^ 2 := by
  obtain ⟨C1, hc1, h1⟩ := family_norm D F hF T
  obtain ⟨C2, hc2, h2⟩ := family_norm D (fun z => F z ^ 2) (hF.pow 2) T
  obtain ⟨C3, hc3, h3⟩ := family_bounds D.smooth (energy_family_smooth F hF)
    (S := Set.Icc 0 T) isCompact_Icc
  obtain ⟨B, hB, hraw⟩ := scalar_moment 2 (by norm_num)
  let C := max C1 (max C2 C3)
  have hC : 0 ≤ C := hc1.trans (le_max_left _ _)
  let A := 8 * (B * C ^ 2 + C ^ 4) + (C + 3 * C ^ 2 + C)
  refine ⟨A, by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · intro x
    have he := (h3 t ht x).1.trans ((le_max_right C2 C3).trans (le_max_right C1 (max C2 C3)))
    refine he.trans ?_
    dsimp [A]
    linarith [show 0 ≤ 8 * (B * C ^ 2 + C ^ 4) by positivity, sq_nonneg C]
  intro s h hh
  let f := fun v => F (t, v)
  have hf : Smooth f := hF.comp (contDiff_const.prodMk contDiff_id)
  let g := smoothTest f hf
  have h0 := (h1 t ht).1.trans (le_max_left C1 (max C2 C3))
  have hD := (h1 t ht).2.1.trans (le_max_left C1 (max C2 C3))
  have hDD := (h1 t ht).2.2.trans (le_max_left C1 (max C2 C3))
  have hD2 := (h2 t ht).2.2.trans ((le_max_left C2 C3).trans (le_max_right C1 (max C2 C3)))
  have hE (x : State) := (h3 t ht x).1.trans
    ((le_max_right C2 C3).trans (le_max_right C1 (max C2 C3)))
  have hfour := centered_fourth D hq f hf s h hh C B hC hB.le hD hE
    (hraw n R β D.hn D.hR D.hβ Ω P q hq f hf s h)
  refine ⟨?_, hfour.trans ?_, ?_⟩
  · exact MemLp.of_bound ((g.continuous.measurable.comp (hq.measurable _)).sub
      ((D.Q h g).continuous.measurable.comp (hq.measurable _))).aestronglyMeasurable
      (‖g‖ + ‖D.Q h g‖) (.of_forall fun o =>
      (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) ((D.Q h g).norm_coe_le_norm _)))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · filter_upwards [conditional_variance D hq g s h] with o ho
    change |condExp (past q s) P
      (fun o => (g (q (s + h) o) - D.Q h g (q s o)) ^ 2) o - _| ≤ _
    rw [ho]
    exact (variance_error D f hf h C hC h0 hD hDD hD2 (q s o)).trans
      (mul_le_mul_of_nonneg_right (by
        dsimp [A]
        linarith [show 0 ≤ 8 * (B * C ^ 2 + C ^ 4) by positivity]) (by positivity))

end

end SigmaModel.FieldMeshCovarianceProof
