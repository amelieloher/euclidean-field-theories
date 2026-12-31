module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import SigmaModel.Statements.Reflection.Edge
public import SigmaModel.Statements.Reflection.Form
public import SigmaModel.Statements.Reflection.Limits
public import SigmaModel.Statements.Reflection.Shifted

/-!
# Assembly of u.s1415.edge, of the three masses and of the shifted trace
(L6606–L6617, L6625–L6633, L7163–L7191)

The neighbour correlation proves nonvanishing before the logarithm is taken.
The edge inequalities use the fixed Rayleigh quotient set from `Defs.Plane`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace SigmaModel

/-- Assemble the real spin mass and the unrestricted transfer mass at the same value, at every positive `β`.
The neighbour correlation excludes a zero rate before the logarithm is taken. -/
theorem planeEdgeAll_assembly (hsym : DyadicPlaneSpinSymmetry.Stmt)
    (hspin : PlaneSpinMoments.Stmt) (hupper : PlaneRayleighExtension.Stmt)
    (hlower : PlaneSpinRayleighLower.Stmt) (hnb : PlaneNeighbourCorrelation.Stmt) :
    PlaneEdgeAll.Stmt := by
  intro n hn β hβ μ hμ
  obtain ⟨_, hmono, hnonneg, ρ, hρ, hrate⟩ := hspin n hn β hβ μ hμ
  have hpair := hupper n hn β hβ μ hμ ρ hρ hrate
  have h1 := hnb n (by omega) β hβ μ hμ
  let S (i : Fin n) (q : Config (Site 0 0) n) : ℝ := (q (0, 0) : Amb n) i
  have hSb (i : Fin n) (q) : |S i q| ≤ 1 := by
    have h2 : ‖(q (0, 0) : Amb n)‖ = 1 := by simp
    simpa [S, h2, Real.norm_eq_abs] using PiLp.norm_apply_le (q (0, 0) : Amb n) i
  have hSc (i : Fin n) : Continuous (S i) := by fun_prop
  have hS (i : Fin n) : IsHalfLocal (S i) := by
    refine ⟨(hSc i).measurable, ⟨1, hSb i⟩, {(0, 0)}, ?_, fun p q h => ?_⟩
    · intro x hx
      rw [Finset.mem_singleton.1 hx]
      exact le_refl (0 : ℤ)
    · have := h (0, 0) (by simp)
      simp only [S, this]
  have hS0 (i : Fin n) : (∫ q, S i q ∂μ.1) = 0 := by
    have hp := hsym n (by omega) β μ hμ (LinearIsometryEquiv.neg ℝ)
    have h2 := integral_map (μ := μ.1) hp.measurable.aemeasurable
      (f := S i) (hSc i).measurable.aestronglyMeasurable
    rw [hp.map_eq] at h2
    have h3 (q : Config (Site 0 0) n) : S i (rotConfig (LinearIsometryEquiv.neg ℝ) q) = - S i q := by
      simp [S, rotConfig, rotSpin]
    simp only [h3, integral_neg] at h2
    linarith
  have hρpos : 0 < ρ := by
    by_contra! h
    have hz := le_antisymm h hρ.1
    have hi (i : Fin n) : reflForm μ.1 (S i) (S i ∘ shiftOne) ≤ 0 := by
      have := hpair (S i) (S i) (hS i) (hS i) (hS0 i) (hS0 i)
      rw [hz, zero_mul] at this
      exact (le_abs_self _).trans this
    have : IsProbabilityMeasure μ.1 := μ.2
    have hsum : axialCorr μ.1 1 = ∑ i, reflForm μ.1 (S i) (S i ∘ shiftOne) := by
      unfold axialCorr reflForm
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        have e1 : reflect q (0, 0) = q (0, 0) := rfl
        have e2 : shiftOne q (0, 0) = q (((1 : ℕ) : ZMod 0), 0) := rfl
        simp only [S, Function.comp_apply, e1, e2, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      · intro i _
        refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun q => ?_)
        · have a1 : Continuous (reflect (n := n)) := by unfold reflect; fun_prop
          have a2 : Continuous (shiftOne (n := n)) := by unfold shiftOne; fun_prop
          exact (((hSc i).comp a1).mul ((hSc i).comp a2)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hSb i _) (hSb i _) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
    exact h1.not_ge (hsum ▸ Finset.sum_nonpos fun i _ => hi i)
  have hpos (k : ℕ) : 0 < axialCorr μ.1 k := by
    by_contra! hk
    have hzero : Tendsto
        (fun j : ℕ => axialCorr μ.1 (j + 1) ^ (1 / ((j + 1 : ℕ) : ℝ))) atTop
        (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with j hj
      have hz : axialCorr μ.1 (j + 1) = 0 :=
        le_antisymm ((hmono (hj.trans (Nat.le_succ j))).trans hk) (hnonneg _)
      rw [hz, Real.zero_rpow (by positivity : (1 / ((j + 1 : ℕ) : ℝ)) ≠ 0)]
    exact hρpos.ne' (tendsto_nhds_unique hrate hzero)
  refine ⟨-Real.log ρ, ⟨hpos, ?_⟩, ?_⟩
  · have hlog := ((Real.continuousAt_log hρpos.ne').tendsto.comp hrate).neg
    refine hlog.congr (fun k => ?_)
    simp only [Function.comp_apply, Real.log_rpow (hpos (k + 1))]
    ring
  · unfold IsTransferMass
    rw [neg_neg, Real.exp_log hρpos]
    refine ⟨?_, hlower n hn β hβ μ hμ ρ hρ hrate⟩
    rintro _ ⟨P, hP, _, hPc, hPP, rfl⟩
    have hbound := (le_abs_self _).trans (hpair P P hP hP hPc hPc)
    rw [← pow_two, Real.sq_sqrt hPP.le] at hbound
    exact (div_le_iff₀ hPP).2 hbound

/-- The reflection of a configuration is measurable. -/
theorem measurable_reflect {n : ℕ} : Measurable (reflect (n := n)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The unit translate of a configuration is measurable. -/
theorem measurable_shiftOne {n : ℕ} : Measurable (shiftOne (n := n)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The integrand of the bond form is integrable on half-plane tests. -/
theorem integrable_reflForm {n : ℕ} (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ]
    {F G : Config (Site 0 0) n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    Integrable (fun q => F (reflect q) * G (shiftOne q)) μ := by
  obtain ⟨C, hC⟩ := hF.2.1
  obtain ⟨D, hD⟩ := hG.2.1
  refine Integrable.of_bound (C := C * D)
    ((hF.1.comp measurable_reflect).mul (hG.1.comp measurable_shiftOne)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC (reflect q)))

/-- The bond form at a difference of two tests. -/
theorem reflForm_sub_sub {n : ℕ} (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ]
    {F G : Config (Site 0 0) n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    reflForm μ (fun q => F q - G q) ((fun q => F q - G q) ∘ shiftOne) =
      reflForm μ F (F ∘ shiftOne) + reflForm μ G (G ∘ shiftOne) -
        (reflForm μ F (G ∘ shiftOne) + reflForm μ G (F ∘ shiftOne)) := by
  have i1 := integrable_reflForm μ hF hF
  have i2 := integrable_reflForm μ hG hG
  have i3 := integrable_reflForm μ hF hG
  have i4 := integrable_reflForm μ hG hF
  have h1 := integral_add i1 i2
  have h2 := integral_add i3 i4
  have h3 := integral_sub (i1.add i2) (i3.add i4)
  simp only [Pi.add_apply] at h1 h2 h3
  unfold reflForm
  simp only [Function.comp_apply]
  rw [← h1, ← h2, ← h3]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  ring

/-- Half-plane tests are closed under differences. -/
theorem IsHalfLocal.sub {n : ℕ} {F G : Config (Site 0 0) n → ℝ} (hF : IsHalfLocal F)
    (hG : IsHalfLocal G) : IsHalfLocal (fun q => F q - G q) := by
  classical
  obtain ⟨mF, ⟨C, hC⟩, A, hA, dA⟩ := hF
  obtain ⟨mG, ⟨D, hD⟩, B, hB, dB⟩ := hG
  refine ⟨mF.sub mG, ⟨C + D, fun q => (abs_sub _ _).trans (add_le_add (hC q) (hD q))⟩,
    A ∪ B, fun x hx => ?_, fun p q h => ?_⟩
  · rcases Finset.mem_union.1 hx with h | h
    exacts [hA x h, hB x h]
  · have h1 := dA fun i hi => h i (by simp only [Finset.coe_union]; exact Or.inl hi)
    have h2 := dB fun i hi => h i (by simp only [Finset.coe_union]; exact Or.inr hi)
    change F p - G p = F q - G q
    rw [h1, h2]

/-- The invariant mass exists by the angular witness, and the class of tests is smaller than for `m_all`. -/
theorem planeMasses_assembly (hcut : PlaneCutPositivity.Stmt)
    (hform : PlaneReflectionTransfer.Stmt) (hspin : PlaneSpinMoments.Stmt)
    (hupper : PlaneRayleighExtension.Stmt) (hedge : PlaneEdgeAll.Stmt)
    (hwitness : PlaneAngularWitness.Stmt) : PlaneMasses.Stmt := by
  intro n hn
  obtain ⟨β₀, hβ₀, hwit⟩ := hwitness n hn
  refine ⟨β₀, hβ₀, fun β hβ μ hμ => ?_⟩
  have hβpos : 0 < β := hβ₀.trans_le hβ
  have hβ0 : 0 ≤ β := hβpos.le
  obtain ⟨m, hsp, hall⟩ := hedge n hn β hβpos μ hμ
  obtain ⟨F, G, hF, hG, iF, iG, cF, cG, hpos⟩ := hwit β hβ μ hμ
  have hn0 : 0 < n := by omega
  have : IsProbabilityMeasure μ.1 := μ.2
  -- one of the two diagonal pairings is positive
  have hsum : 0 < reflForm μ.1 F (F ∘ shiftOne) + reflForm μ.1 G (G ∘ shiftOne) := by
    have h0 := (hcut n hn0 β hβ0 μ hμ _ (hF.sub hG)).2
    have hsym : reflForm μ.1 G (F ∘ shiftOne) = reflForm μ.1 F (G ∘ shiftOne) := by
      obtain ⟨-, h2, -⟩ := hform n hn0 β hβ0 μ hμ G F hG hF
      rw [h2]
      have h4 : IsHalfLocal (G ∘ shiftOne) := by
        obtain ⟨mG, ⟨D, hD⟩, B, hB, dB⟩ := hG
        refine ⟨mG.comp measurable_shiftOne, ⟨D, fun q => hD _⟩,
          B.map ⟨fun x : Site 0 0 => (x.1 + 1, x.2), fun x y h => by
            simpa [Prod.ext_iff] using h⟩, fun x hx => ?_, fun p q h => dB fun i hi => ?_⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          have : (0 : ℤ) ≤ coordInt y.1 := hB y hy
          change (0 : ℤ) ≤ coordInt y.1 + 1
          omega
        · exact h _ (by simpa using ⟨i.1, i.2, hi, rfl⟩)
      exact (hform n hn0 β hβ0 μ hμ (G ∘ shiftOne) F h4 hF).1
    rw [reflForm_sub_sub μ.1 hF hG, hsym] at h0
    linarith
  obtain ⟨P, hP, iP, cP, hPP⟩ : ∃ P, IsHalfLocal P ∧ IsOInvariant P ∧ (∫ q, P q ∂μ.1) = 0 ∧
      0 < reflForm μ.1 P (P ∘ shiftOne) := by
    by_cases h : 0 < reflForm μ.1 F (F ∘ shiftOne)
    · exact ⟨F, hF, iF, cF, h⟩
    · exact ⟨G, hG, iG, cG, by linarith⟩
  have hnorm : 0 < reflForm μ.1 P P := by
    -- the Rayleigh bound excludes a zero norm
    refine lt_of_le_of_ne (hcut n hn0 β hβ0 μ hμ P hP).1 fun h => ?_
    obtain ⟨_, _, _, ρ, hρ, hrate⟩ := hspin n hn β hβpos μ hμ
    have hb := hupper n hn β hβpos μ hμ ρ hρ hrate P P hP hP cP cP
    rw [← h, Real.sqrt_zero, mul_zero, mul_zero] at hb
    exact hPP.not_ge ((le_abs_self _).trans hb)
  let S := transferRatios μ.1 IsOInvariant
  have hmem : reflForm μ.1 P (P ∘ shiftOne) / reflForm μ.1 P P ∈ S :=
    ⟨P, hP, iP, cP, hnorm, rfl⟩
  have hle : ∀ r ∈ S, r ≤ Real.exp (-m) := by
    rintro r ⟨Q, hQ, _, cQ, nQ, rfl⟩
    exact hall.1 ⟨Q, hQ, trivial, cQ, nQ, rfl⟩
  have hlub : IsLUB S (sSup S) := isLUB_csSup ⟨_, hmem⟩ ⟨_, hle⟩
  have hsup : 0 < sSup S := (div_pos hPP hnorm).trans_le (hlub.1 hmem)
  refine ⟨m, -Real.log (sSup S), hsp, hall, ?_, ?_⟩
  · unfold IsTransferMass
    rw [neg_neg, Real.exp_log hsup]
    exact hlub
  · have := Real.log_le_log hsup (csSup_le ⟨_, hmem⟩ hle)
    rw [Real.log_exp] at this
    linarith

/-- The cyclic successor is a permutation. -/
theorem cycleNext_bijective (w : ℕ) : Function.Bijective (Bg.cycleNext (m := w)) := by
  rw [← Finite.injective_iff_bijective]
  intro i j h
  have h1 : (i.val + 1) % w = (j.val + 1) % w := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have h2 : i.val ≡ j.val [MOD w] := Nat.ModEq.add_right_cancel' 1 h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 hi hj

/-- The shifted trace from the abstract twisted trace and the geometry of the inclined torus. -/
theorem rowShiftedTrace_assembly (hhs : Bg.TraceTwistedPowers.Stmt.{0, 0})
    (hcyc : RowShiftedCycle.Stmt) : RowShiftedTrace.Stmt := by
  intro n hn β t w y _ ht ν K hK U hU ι e _
  have : NeZero t := ⟨by omega⟩
  have := isProbabilityMeasure_sphUnif hn
  have hν : IsProbabilityMeasure ν := by unfold ν productUnif; infer_instance
  let p : Equiv.Perm (Fin w) := Equiv.ofBijective _ (cycleNext_bijective w) ^ y
  have hp (i : Fin w) : p i = Bg.cycleNext^[y] i := by
    simp only [p, ← Equiv.Perm.iterate_eq_pow]; rfl
  let σ : Config (Fin w) n ≃ᵐ Config (Fin w) n :=
    MeasurableEquiv.piCongrLeft (fun _ => Sph n) p.symm
  have hσ (q : Config (Fin w) n) : σ q = fun i => q (Bg.cycleNext^[y] i) := by
    funext i
    rw [← hp]
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin w => Sph n) p.symm q (p i)
    rwa [Equiv.symm_apply_apply] at this
  have hσm : MeasurePreserving σ ν ν :=
    measurePreserving_piCongrLeft (fun _ : Fin w => sphUnif n) p.symm
  have hk : Continuous (rowTransferKernel (n := n) (w := w) β) := by
    unfold rowTransferKernel; fun_prop
  obtain ⟨h1, -, h2⟩ := hhs _ ν _ hk K hK ι e σ hσm U (fun f => by simpa only [hσ] using hU f) t ht
  refine ⟨h1, h2.trans ?_⟩
  rw [← hcyc n hn β t w y, ← hσm.integral_comp σ.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change Bg.kernelPow ν (rowTransferKernel β) t (σ q, σ.symm (σ q)) = _
  rw [σ.symm_apply_apply, hσ]

end SigmaModel
