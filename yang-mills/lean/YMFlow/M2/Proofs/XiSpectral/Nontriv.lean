module

public import YMFlow.M2.Proofs.XiSpectral.Alg

/-!
# x.xispectral, step 5: a function with mean zero and positive reflection form

`Ψ₀ = ρ(U(p₀))` for the plaquette `p₀` at `0` in the directions `0, 1`. Its links lie in `{x₄ = 0}`
and are not in the direction `3`, so `Ψ₀ ∘ Θ = Ψ₀` and `B(Ψ₀ - m, Ψ₀ - m) = E[(Ψ₀ - m)²]`. The law of
the four links under `μ` has a positive density with respect to Haar measure (M1 Marginal), so this
variance is positive unless `ρ(U(p₀))` is constant on `SU(N)⁴`, which it is not for `N ≥ 2`.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.XiSpectral

open YMFlow InfVol

variable {N : ℕ}

/-- The four links of the plaquette `p₀`. -/
private def lk1 : Link ℤ := (0, 0)
private def lk2 : Link ℤ := (unit 0, 1)
private def lk3 : Link ℤ := (unit 1, 0)
private def lk4 : Link ℤ := (0, 1)

/-- The links of `p₀`. -/
private def Y0 : Finset (Link ℤ) := {lk1, lk2, lk3, lk4}

private theorem m1 : lk1 ∈ Y0 := by simp [Y0]
private theorem m2 : lk2 ∈ Y0 := by simp [Y0]
private theorem m3 : lk3 ∈ Y0 := by simp [Y0]
private theorem m4 : lk4 ∈ Y0 := by simp [Y0]

/-- `ρ` of the holonomy, as a function on `SU(N)^{Y₀}`. -/
private def f0 (u : ↥Y0 → SU N) : ℝ :=
  rho (u ⟨lk1, m1⟩ * u ⟨lk2, m2⟩ * (u ⟨lk3, m3⟩)⁻¹ * (u ⟨lk4, m4⟩)⁻¹)

private theorem continuous_f0 : Continuous (f0 (N := N)) := by
  unfold f0
  exact (continuous_rho N).comp (by fun_prop)

private theorem continuous_restr : Continuous (restr (N := N) Y0) :=
  continuous_pi fun _ => continuous_apply _

private theorem rho_conj (g V : SU N) : rho (g * V * g⁻¹) = rho V := by
  have h : ((g * V * g⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) =
      (g : Matrix (Fin N) (Fin N) ℂ) * V * star (g : Matrix (Fin N) (Fin N) ℂ) := rfl
  have hg : star (g : Matrix (Fin N) (Fin N) ℂ) * g = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2))
  have ht : ((g * V * g⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ).trace =
      (V : Matrix (Fin N) (Fin N) ℂ).trace := by
    rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  unfold rho
  rw [ht]

private theorem gaugeInv_f0 : GaugeInv fun U : Field ℤ (SU N) => f0 (restr Y0 U) := by
  intro g U
  have key : ∀ a b c d x y z w : SU N, (x * a * y⁻¹) * (y * b * z⁻¹) * (w * c * z⁻¹)⁻¹ *
      (x * d * w⁻¹)⁻¹ = x * (a * b * c⁻¹ * d⁻¹) * x⁻¹ := by
    intros; group
  have hc : (unit 1 : Pt ℤ) + unit 0 = unit 0 + unit 1 := add_comm _ _
  simp only [f0, restr, gaugeAct, Link.tgt, lk1, lk2, lk3, lk4, zero_add, hc]
  rw [key]
  exact rho_conj _ _

private theorem pull_fix (U : Field ℤ (SU N)) (x : Pt ℤ) (j : Dir) (hj : j ≠ 3) (hx : x 3 = 0) :
    reflect4.pull U (x, j) = U (x, j) := by
  have hs : ∀ k, (1 : Equiv.Perm Dir).symm k = k := fun _ => rfl
  have happ : reflect4.apply x = x := by
    funext k
    by_cases hk : k = 3
    · subst hk
      simp [reflect4, Sym.apply, Sym.sgn, hx, hs]
    · simp [reflect4, Sym.apply, Sym.sgn, hk, hs]
  have hl : reflect4.applyLink (x, j) = ((x, j), true) := by
    simp only [Sym.applyLink]
    have h1 : reflect4.perm j = j := rfl
    have h2 : reflect4.flip j = false := by simp [reflect4, hj]
    simp [h1, h2, happ]
  simp [Sym.pull, hl]

private theorem f0_pull (U : Field ℤ (SU N)) :
    f0 (restr Y0 (reflect4.pull U)) = f0 (restr Y0 U) := by
  simp only [f0, restr, lk1, lk2, lk3, lk4]
  rw [pull_fix U 0 0 (by decide) rfl, pull_fix U (unit 0) 1 (by decide) (by simp [unit]),
    pull_fix U (unit 1) 0 (by decide) (by simp [unit]), pull_fix U 0 1 (by decide) rfl]

private theorem mem_f0 : (fun U : Field ℤ (SU N) => f0 (restr Y0 U)) ∈ positiveAlgebra N := by
  refine ⟨continuous_f0.comp continuous_restr, gaugeInv_f0, Y0, ?_, ?_⟩
  · intro e he
    simp only [Y0, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [lk1, lk2, lk3, lk4, unit]
  · intro U U' h
    have : restr Y0 U = restr Y0 U' := funext fun e => h e.1 e.2
    simp only [this]

/-- An element of `SU(N)`, `N ≥ 2`, with `ρ > 0`: `diag(-1, -1, 1, …, 1)`. -/
private theorem exists_rho_pos (hN : 2 ≤ N) : ∃ g : SU N, 0 < rho g := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  set d : Fin (n + 2) → ℂ := fun i => if i.val < 2 then -1 else 1 with hd
  have hd2 : ∀ i, d i * star (d i) = 1 := by
    intro i; simp only [hd]; split_ifs <;> simp
  have hmem : Matrix.diagonal d ∈ Matrix.specialUnitaryGroup (Fin (n + 2)) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.det_diagonal]
    refine ⟨?_, ?_⟩
    · rw [← Matrix.diagonal_one]
      congr 1
      funext i
      exact hd2 i
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have : ∏ i : Fin n, d i.succ.succ = 1 :=
        Finset.prod_eq_one fun i _ => by simp [hd]
      rw [this]
      simp [hd]
  refine ⟨⟨_, hmem⟩, ?_⟩
  unfold rho
  simp only [Matrix.trace_diagonal, Complex.re_sum]
  have hlt : ∑ i : Fin (n + 2), (d i).re < ∑ _i : Fin (n + 2), (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun i _ => by simp only [hd]; split_ifs <;> norm_num) ⟨0, by simp, ?_⟩
    simp [hd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  rw [sub_pos, div_lt_one hpos]
  exact_mod_cast hlt

private theorem rho_one : rho (1 : SU N) = 0 ∨ N = 0 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact Or.inr h
  · left
    unfold rho
    simp only [OneMemClass.coe_one, Matrix.trace_one, Fintype.card_fin]
    have : (N : ℝ) ≠ 0 := by positivity
    simp [this]

/-- `f0` is not constant. -/
private theorem f0_nonconst (hN : 2 ≤ N) (m : ℝ) : ∃ u : ↥Y0 → SU N, f0 u ≠ m := by
  obtain ⟨g, hg⟩ := exists_rho_pos hN
  have h1 : f0 (fun _ : ↥Y0 => (1 : SU N)) = 0 := by
    have := (rho_one (N := N)).resolve_right (by omega)
    simpa [f0] using this
  classical
  let u : ↥Y0 → SU N := fun e => if e.1 = lk1 then g else 1
  have h2 : f0 u = rho g := by
    have n2 : lk2 ≠ lk1 := by simp [lk1, lk2]
    have n3 : lk3 ≠ lk1 := by
      intro h
      have := congrArg (fun e : Link ℤ => e.1 1) h
      simp [lk1, lk3, unit] at this
    have n4 : lk4 ≠ lk1 := by simp [lk1, lk4]
    simp [f0, u, n2, n3, n4]
  by_cases hm : m = 0
  · exact ⟨u, by rw [h2, hm]; exact hg.ne'⟩
  · exact ⟨fun _ => 1, by rw [h1]; exact Ne.symm hm⟩

/-- `haarSU N` charges every nonempty open set. -/
private instance : Measure.IsOpenPosMeasure (haarSU N) := by
  unfold haarSU; infer_instance

private instance : IsProbabilityMeasure (haarSU N) := isProbabilityMeasure_haarSU N

/-- **The complement is not zero**: a function of `𝒜_c` with mean zero and `B(Ψ, Ψ) > 0`. -/
theorem exists_nontrivial (hN : 2 ≤ N) (hMarg : Marginal.Stmt N) {β : ℝ} {L₂ : ℕ+}
    {μ : ProbabilityMeasure (Field ℤ (SU N))} (hμ : IsInfiniteVolumeLimit N β L₂ μ) :
    ∃ Ψ ∈ positiveAlgebra N, ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) = 0 ∧
      0 < Murp.B μ Ψ Ψ := by
  obtain ⟨L, hdiv, htend, hconv⟩ := hμ
  obtain ⟨p, hpc, hpb, hmap, -⟩ := (hMarg β L₂ μ L hdiv htend hconv Y0).2
  set Ψ₀ : Field ℤ (SU N) → ℝ := fun U => f0 (restr Y0 U) with hΨ₀
  have hc₀ : Continuous Ψ₀ := continuous_f0.comp continuous_restr
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Field ℤ (SU N))).exists_bound_of_continuousOn
    hc₀.continuousOn
  have hint₀ : Integrable Ψ₀ (μ : Measure (Field ℤ (SU N))) :=
    Integrable.of_bound hc₀.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun U => hM U (Set.mem_univ _))
  set m := ∫ U, Ψ₀ U ∂(μ : Measure (Field ℤ (SU N))) with hm
  set Ψ : Field ℤ (SU N) → ℝ := Ψ₀ + (-m) • (1 : Field ℤ (SU N) → ℝ) with hΨ
  have hΨv : ∀ U, Ψ U = Ψ₀ U - m := fun U => by simp [hΨ, sub_eq_add_neg]
  refine ⟨Ψ, mem_add mem_f0 (mem_smul one_mem _), ?_, ?_⟩
  · simp only [hΨv]
    rw [integral_sub hint₀ (integrable_const m)]
    simp [← hm]
  · have hpull : ∀ U, Ψ (reflect4.pull U) = Ψ U := fun U => by
      rw [hΨv, hΨv, hΨ₀]
      simp only [f0_pull]
    have hB : Murp.B μ Ψ Ψ = ∫ U, Ψ U * Ψ U ∂(μ : Measure (Field ℤ (SU N))) := by
      simp only [Murp.B, hpull]
    rw [hB]
    have hcΨ : Continuous Ψ := by
      have : Ψ = fun U => Ψ₀ U - m := funext hΨv
      rw [this]; exact hc₀.sub continuous_const
    obtain ⟨M', hM'⟩ := (isCompact_univ (X := Field ℤ (SU N))).exists_bound_of_continuousOn
      (hcΨ.mul hcΨ).continuousOn
    have hint : Integrable (fun U => Ψ U * Ψ U) (μ : Measure (Field ℤ (SU N))) :=
      Integrable.of_bound (hcΨ.mul hcΨ).aestronglyMeasurable M'
        (Filter.Eventually.of_forall fun U => hM' U (Set.mem_univ _))
    rw [integral_pos_iff_support_of_nonneg (fun U => mul_self_nonneg _) hint]
    set S : Set (↥Y0 → SU N) := {u | f0 u ≠ m} with hS
    have hSo : IsOpen S := isOpen_ne_fun continuous_f0 continuous_const
    have hsupp : Function.support (fun U => Ψ U * Ψ U) = restr Y0 ⁻¹' S := by
      ext U
      simp [hΨv, hS, sub_eq_zero, hΨ₀]
    rw [hsupp, ← Measure.map_apply continuous_restr.measurable hSo.measurableSet, hmap]
    have hne : S.Nonempty := f0_nonconst hN m
    haveI : (haarY N Y0).IsOpenPosMeasure := by unfold haarY; infer_instance
    have hpos : haarY N Y0 S ≠ 0 := hSo.measure_ne_zero _ hne
    refine pos_iff_ne_zero.mpr fun h0 => hpos ?_
    rw [withDensity_apply_eq_zero' (f := fun u => ENNReal.ofReal (p u))
      hpc.measurable.ennreal_ofReal.aemeasurable] at h0
    have : {u : ↥Y0 → SU N | ENNReal.ofReal (p u) ≠ 0} = Set.univ := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_lt_of_le (Real.exp_pos _) (hpb u).1
    rw [this, Set.univ_inter] at h0
    exact h0

end YMFlow.M2.Proofs.XiSpectral
