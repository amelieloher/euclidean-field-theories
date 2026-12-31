module

public import SigmaModel.Statements.Reflection.Edge
public import SigmaModel.Proofs.Reflection.Neighbour.Tilt
public import SigmaModel.Proofs.Bg.Laws.Tower.ExteriorField

/-!
# `PlaneAngularWitness` (L6625–L6631)

For the qualitative witness, condition on two spins in the first row to the
right of the cut. Weight their dot product by the inverse of the Gibbs factor
for their three neighbours on the right. The two remaining spin tilts are
towards the matching left spins. The resulting covariance detects the
nonconstant dot product of the two tilted means.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SigmaModel
namespace ReflectionNeighbour

private def site (a b : ℤ) : Site 0 0 := (a, b)

private def spinPair : Finset (Site 0 0) := {site 1 0, site 1 2}

private def pairIndex : Fin 2 ≃ spinPair where
  toFun i := if i = 0 then ⟨site 1 0, by decide⟩ else ⟨site 1 2, by decide⟩
  invFun x := if x.1 = site 1 0 then 0 else 1
  left_inv := by decide
  right_inv := by decide

private noncomputable def rightField {n : ℕ} (q : Config (Site 0 0) n) (a b : ℤ) : Amb n :=
  (q (site (a + 1) b) : Amb n) + q (site a (b + 1)) + q (site a (b - 1))

private noncomputable def rightExponent {n : ℕ} (β : ℝ) (q : Config (Site 0 0) n) (a : ℤ) : ℝ :=
  β * (⟪(q (site a 0) : Amb n), rightField q a 0⟫ +
    ⟪(q (site a 2) : Amb n), rightField q a 2⟫)

private noncomputable def rightTest {n : ℕ} (β c : ℝ) (a : ℤ) (q : Config (Site 0 0) n) : ℝ :=
  Real.exp (-rightExponent β q a) * (⟪(q (site a 0) : Amb n), (q (site a 2) : Amb n)⟫ - c)

private noncomputable def leftTest {n : ℕ} (β : ℝ) (q : Config (Site 0 0) n) : ℝ :=
  ⟪tiltedMean β (q (site 0 0)), tiltedMean β (q (site 0 2))⟫

private theorem rightTest_continuous {n : ℕ} (β c : ℝ) (a : ℤ) :
    Continuous (rightTest (n := n) β c a) := by
  unfold rightTest rightExponent rightField
  fun_prop

private theorem leftTest_continuous {n : ℕ} (hn : 0 < n) (β : ℝ) :
    Continuous (leftTest (n := n) β) := by
  exact Continuous.inner (𝕜 := ℝ) ((tiltedMean_continuous hn β).comp (continuous_apply _))
    ((tiltedMean_continuous hn β).comp (continuous_apply _))

private theorem pair_law {n : ℕ} (hn : 0 < n) (β : ℝ) (η : Config (Site 0 0) n) :
    let E (q : Config spinPair n) :=
      β * ⟪(q (pairIndex 0) : Amb n), (η (site 0 0) : Amb n)⟫ +
      β * ⟪(q (pairIndex 1) : Amb n), (η (site 0 2) : Amb n)⟫ +
      rightExponent β (glue spinPair q η) 1
    condLaw β spinPair η = normalize ((productUnif spinPair n).withDensity
      fun q => ENNReal.ofReal (Real.exp (E q))) := by
  rw [Bg.CondLawExteriorField.proof n 0 0 hn β spinPair η]
  congr 2
  funext q
  have hout (i j : Fin 2) : (pairIndex i : Site 0 0) + step 0 0 j ∉ spinPair := by
    fin_cases i <;> fin_cases j <;> decide
  have hout' (i j : Fin 2) : (pairIndex i : Site 0 0) - step 0 0 j ∉ spinPair := by
    fin_cases i <;> fin_cases j <;> decide
  have hleft : glue spinPair q η (site 1 0) = q (pairIndex 0) := glue_of_mem _ _ (by decide)
  have hright : glue spinPair q η (site 1 2) = q (pairIndex 1) := glue_of_mem _ _ (by decide)
  have hfield₀ : rightField (glue spinPair q η) 1 0 = rightField η 1 0 := by
    unfold rightField
    rw [glue_of_notMem _ _ (by decide : site (1 + 1) 0 ∉ spinPair),
      glue_of_notMem _ _ (by decide : site 1 (0 + 1) ∉ spinPair),
      glue_of_notMem _ _ (by decide : site 1 (0 - 1) ∉ spinPair)]
  have hfield₁ : rightField (glue spinPair q η) 1 2 = rightField η 1 2 := by
    unfold rightField
    rw [glue_of_notMem _ _ (by decide : site (1 + 1) 2 ∉ spinPair),
      glue_of_notMem _ _ (by decide : site 1 (2 + 1) ∉ spinPair),
      glue_of_notMem _ _ (by decide : site 1 (2 - 1) ∉ spinPair)]
  have h₀ : Bg.exteriorField spinPair η (pairIndex 0) =
      (η (site 0 0) : Amb n) + rightField η 1 0 := by
    simp only [Bg.exteriorField, Fin.sum_univ_two, hout, hout', ite_false, rightField]
    change ((η (site 2 0) : Amb n) + η (site 0 0)) +
      ((η (site 1 1) : Amb n) + η (site 1 (-1))) =
      (η (site 0 0) : Amb n) + ((η (site 2 0) : Amb n) + η (site 1 1) + η (site 1 (-1)))
    abel
  have h₁ : Bg.exteriorField spinPair η (pairIndex 1) =
      (η (site 0 2) : Amb n) + rightField η 1 2 := by
    simp only [Bg.exteriorField, Fin.sum_univ_two, hout, hout', ite_false, rightField]
    change ((η (site 2 2) : Amb n) + η (site 0 2)) +
      ((η (site 1 3) : Amb n) + η (site 1 1)) =
      (η (site 0 2) : Amb n) + ((η (site 2 2) : Amb n) + η (site 1 3) + η (site 1 1))
    abel
  simp_rw [← Equiv.sum_comp pairIndex]
  simp only [Fin.sum_univ_two, hout, dite_false, add_zero, neg_zero,
    zero_add, h₀, h₁, rightExponent, hleft, hright, hfield₀, hfield₁, inner_add_right]
  congr 2
  ring

private theorem pair_reference_integral {n : ℕ} (hn : 0 < n) (β c : ℝ) (v w : Sph n) :
    (∫ q : Config spinPair n, spinWeight β v (q (pairIndex 0)) *
      spinWeight β w (q (pairIndex 1)) * (⟪(q (pairIndex 0) : Amb n),
        (q (pairIndex 1) : Amb n)⟫ - c) ∂productUnif spinPair n) =
      (spinMass β v * spinMass β w) * (⟪tiltedMean β v, tiltedMean β w⟫ - c) := by
  let := isProbabilityMeasure_sphUnif hn
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => Sph n) pairIndex.symm
  have he (q : Config spinPair n) (i : Fin 2) : e q i = q (pairIndex i) := by
    change Equiv.piCongrLeft (fun _ : Fin 2 => Sph n) pairIndex.symm q i = q (pairIndex i)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => Sph n) pairIndex.symm q (pairIndex i)
  have hE : MeasurePreserving e (productUnif spinPair n) (productUnif (Fin 2) n) :=
    measurePreserving_piCongrLeft (fun _ : Fin 2 => sphUnif n) pairIndex.symm
  have h := (measurePreserving_piFinTwo (fun _ : Fin 2 => sphUnif n)).comp hE
  let f (p : Sph n × Sph n) :=
    spinWeight β v p.1 * spinWeight β w p.2 * (⟪(p.1 : Amb n), (p.2 : Amb n)⟫ - c)
  have hf (z : Sph n) : Continuous (spinWeight β z) :=
    (spinWeight_continuous β).comp (continuous_const.prodMk continuous_id)
  have hc : Continuous f := ((hf v).comp continuous_fst |>.mul ((hf w).comp continuous_snd)).mul
    (((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
  let T := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Sph n) ∘ e
  have hp : (∫ p, f p ∂Measure.map T (productUnif spinPair n)) =
      ∫ q, f (T q) ∂productUnif spinPair n :=
    integral_map h.measurable.aemeasurable hc.aestronglyMeasurable
  have hmap : Measure.map T (productUnif spinPair n) = _ := h.map_eq
  rw [hmap] at hp
  have heq (q : Config spinPair n) :
      f ((MeasurableEquiv.piFinTwo (fun _ => Sph n) ∘ e) q) =
        spinWeight β v (q (pairIndex 0)) * spinWeight β w (q (pairIndex 1)) *
          (⟪(q (pairIndex 0) : Amb n), (q (pairIndex 1) : Amb n)⟫ - c) := by
    change f (e q 0, e q 1) = _
    rw [he, he]
  have hform := pair_spin_integral hn β c v w
  change (∫ p, f p ∂_) = _ at hform
  rw [← hform, hp]
  exact integral_congr_ae (.of_forall fun q => (heq q).symm)

private theorem pair_update {n : ℕ} (hn : 0 < n) (β c : ℝ) (η : Config (Site 0 0) n) :
    let J := ∫ q, (leftTest β (glue spinPair q η) - c) *
      rightTest β c 1 (glue spinPair q η) ∂condLaw β spinPair η
    0 ≤ J ∧ (leftTest β η ≠ c → 0 < J) := by
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif spinPair n) := by
    unfold productUnif
    infer_instance
  let v := η (site 0 0)
  let w := η (site 0 2)
  let B (q : Config spinPair n) := rightExponent β (glue spinPair q η) 1
  let E (q : Config spinPair n) :=
    β * ⟪(q (pairIndex 0) : Amb n), (v : Amb n)⟫ +
    β * ⟪(q (pairIndex 1) : Amb n), (w : Amb n)⟫ + B q
  have hB : Continuous B := by
    have h : Continuous (fun p : Config (Site 0 0) n => rightExponent β p 1) := by
      unfold rightExponent rightField
      fun_prop
    exact h.comp (continuous_glue spinPair η)
  have hE : Continuous E := by
    unfold E
    fun_prop (disch := exact hB)
  have hcalc (q : Config spinPair n) :
      Real.exp (E q) * ((leftTest β (glue spinPair q η) - c) *
        rightTest β c 1 (glue spinPair q η)) =
      (leftTest β η - c) * (spinWeight β v (q (pairIndex 0)) *
        spinWeight β w (q (pairIndex 1)) * (⟪(q (pairIndex 0) : Amb n),
          (q (pairIndex 1) : Amb n)⟫ - c)) := by
    have hleft : leftTest β (glue spinPair q η) = leftTest β η := by
      unfold leftTest
      rw [glue_of_notMem _ _ (by decide : site 0 0 ∉ spinPair),
        glue_of_notMem _ _ (by decide : site 0 2 ∉ spinPair)]
    have h₀ : glue spinPair q η (site 1 0) = q (pairIndex 0) := glue_of_mem _ _ (by decide)
    have h₁ : glue spinPair q η (site 1 2) = q (pairIndex 1) := glue_of_mem _ _ (by decide)
    have hcancel : Real.exp (B q) * Real.exp (-B q) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [E, Real.exp_add, rightTest, h₀, h₁, hleft, spinWeight_eq]
    calc
      _ = (Real.exp (B q) * Real.exp (-B q)) *
          ((leftTest β η - c) * (spinWeight β v (q (pairIndex 0)) *
            spinWeight β w (q (pairIndex 1)) * (⟪(q (pairIndex 0) : Amb n),
              (q (pairIndex 1) : Amb n)⟫ - c))) := by
        simp only [spinWeight_eq]
        unfold B
        ring
      _ = _ := by rw [hcancel, one_mul, spinWeight_eq, spinWeight_eq]
  let f (q : Config spinPair n) :=
    (leftTest β (glue spinPair q η) - c) * rightTest β c 1 (glue spinPair q η)
  have hJ : (∫ q, f q ∂condLaw β spinPair η) =
      (∫ q, Real.exp (E q) ∂productUnif spinPair n)⁻¹ *
        ((leftTest β η - c) * ((spinMass β v * spinMass β w) *
          (⟪tiltedMean β v, tiltedMean β w⟫ - c))) := by
    have hLaw := pair_law hn β η
    change condLaw β spinPair η = normalize ((productUnif spinPair n).withDensity
      fun q => ENNReal.ofReal (Real.exp (E q))) at hLaw
    rw [hLaw, expDensity_integral (productUnif spinPair n) hE f]
    congr 1
    calc
      _ = ∫ q : Config spinPair n, (leftTest β η - c) *
          (spinWeight β v (q (pairIndex 0)) * spinWeight β w (q (pairIndex 1)) *
            (⟪(q (pairIndex 0) : Amb n), (q (pairIndex 1) : Amb n)⟫ - c))
              ∂productUnif spinPair n :=
        integral_congr_ae (.of_forall hcalc)
      _ = _ := by rw [integral_const_mul, pair_reference_integral hn β c v w]
  change 0 ≤ (∫ q, f q ∂condLaw β spinPair η) ∧
    (leftTest β η ≠ c → 0 < ∫ q, f q ∂condLaw β spinPair η)
  rw [hJ]
  have hpos : 0 < (∫ q, Real.exp (E q) ∂productUnif spinPair n)⁻¹ *
      (spinMass β v * spinMass β w) :=
    mul_pos (inv_pos.mpr (integral_exp_pos hE))
      (mul_pos (spinMass_pos hn β v) (spinMass_pos hn β w))
  have hsq :
      (∫ q, Real.exp (E q) ∂productUnif spinPair n)⁻¹ *
        ((leftTest β η - c) * ((spinMass β v * spinMass β w) *
          (⟪tiltedMean β v, tiltedMean β w⟫ - c))) =
      ((∫ q, Real.exp (E q) ∂productUnif spinPair n)⁻¹ *
        (spinMass β v * spinMass β w)) * (leftTest β η - c) ^ 2 := by
    unfold leftTest v w
    ring
  rw [hsq]
  exact ⟨mul_nonneg hpos.le (sq_nonneg _),
    fun h => mul_pos hpos (sq_pos_of_ne_zero (sub_ne_zero.mpr h))⟩

private theorem left_variance_pos {n : ℕ} {hn : 0 < n} {β : ℝ} (hβ : 0 < β)
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ) (c : ℝ) :
    0 < ∫ q, (leftTest β q - c) ^ 2 ∂μ.1 := by
  let u : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩
  let g : Amb n ≃ₗᵢ[ℝ] Amb n := LinearIsometryEquiv.neg ℝ
  let qPos : Config (Site 0 0) n := fun _ => u
  let qNeg : Config (Site 0 0) n := fun x => if x = site 0 2 then rotSpin g u else u
  have hPos : leftTest β qPos = ‖tiltedMean β u‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hNeg : leftTest β qNeg = -‖tiltedMean β u‖ ^ 2 := by
    have hne : site 0 0 ≠ site 0 2 := by decide
    simp only [leftTest, qNeg, hne, ite_false, ite_true, tiltedMean_rotate hn]
    change ⟪tiltedMean β u, -tiltedMean β u⟫ = _
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
  have hneq : leftTest β qPos ≠ leftTest β qNeg := by
    have hp := pow_pos (norm_pos_iff.mpr (tiltedMean_ne_zero hn hβ u)) 2
    rw [hPos, hNeg]
    linarith
  obtain ⟨q, hq⟩ : ∃ q, leftTest β q ≠ c := by
    by_cases h : leftTest β qPos = c
    · exact ⟨qNeg, fun h' => hneq (h.trans h'.symm)⟩
    · exact ⟨qPos, h⟩
  refine dyadic_local_integral_pos hμ {site 0 0, site 0 2}
    (((leftTest_continuous hn β).sub continuous_const).pow 2) (fun _ _ h => ?_)
    (fun p => sq_nonneg (leftTest β p - c)) q (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))
  unfold leftTest
  rw [h (site 0 0) (by simp), h (site 0 2) (by simp)]

private theorem left_right_pairing_pos {n : ℕ} {hn : 0 < n} {β : ℝ} (hβ : 0 < β)
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ) (c : ℝ) :
    0 < ∫ q, (leftTest β q - c) * rightTest β c 1 q ∂μ.1 := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let F (q : Config (Site 0 0) n) := (leftTest β q - c) * rightTest β c 1 q
  have hF : Continuous F := ((leftTest_continuous hn β).sub continuous_const).mul
    (rightTest_continuous β c 1)
  have hfub := (Bg.CondLawFubini.proof n 0 0 hn β μ.1 spinPair ((dyadicGibbs hμ).2 spinPair)
    ℝ F (compact_integrable hF)).2
  change 0 < ∫ q, F q ∂μ.1
  rw [← hfub.2]
  apply (integral_pos_iff_support_of_nonneg (fun η => (pair_update hn β c η).1) hfub.1).2
  have hV := (integral_pos_iff_support_of_nonneg (fun q => sq_nonneg (leftTest β q - c))
    (compact_integrable (((leftTest_continuous hn β).sub continuous_const).pow 2))).mp
      (left_variance_pos hβ hμ c)
  refine hV.trans_le (measure_mono fun q hq => ?_)
  have hne : leftTest β q ≠ c := by
    intro he
    apply hq
    change (leftTest β q - c) ^ 2 = 0
    rw [he, sub_self]
    norm_num
  exact ((pair_update hn β c q).2 hne).ne'

private theorem halfLocal_of_continuous {n : ℕ} {F : Config (Site 0 0) n → ℝ}
    (hF : Continuous F) (Q : Finset (Site 0 0))
    (hQ : ∀ x ∈ Q, 0 ≤ coordInt x.1) (hdep : DependsOn F (Q : Set (Site 0 0))) :
    IsHalfLocal F := by
  refine ⟨hF.measurable, ?_, Q, hQ, hdep⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun q => by simpa [Real.norm_eq_abs] using hC q (Set.mem_univ q)⟩

private theorem leftTest_invariant {n : ℕ} (hn : 0 < n) (β : ℝ) :
    IsOInvariant (leftTest (n := n) β) := by
  intro g q
  simp only [leftTest, rotConfig, tiltedMean_rotate hn, g.inner_map_map]

private theorem rightTest_invariant {n : ℕ} (β c : ℝ) (a : ℤ) :
    IsOInvariant (rightTest (n := n) β c a) := by
  intro g q
  have hfield (b : ℤ) : rightField (rotConfig g q) a b = g (rightField q a b) := by
    simp [rightField, rotConfig, rotSpin, map_add]
  simp only [rightTest, rightExponent, hfield, rotConfig]
  change Real.exp (-(β * (⟪g _, g _⟫ + ⟪g _, g _⟫))) * (⟪g _, g _⟫ - c) = _
  simp only [g.inner_map_map]

private theorem angular_witness {n : ℕ} {hn : 0 < n} {β : ℝ} (hβ : 0 < β)
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ) :
    ∃ F G : Config (Site 0 0) n → ℝ, IsHalfLocal F ∧ IsHalfLocal G ∧
      IsOInvariant F ∧ IsOInvariant G ∧ (∫ q, F q ∂μ.1) = 0 ∧ (∫ q, G q ∂μ.1) = 0 ∧
      0 < reflForm μ.1 F (G ∘ shiftOne) := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let c := ∫ q, leftTest β q ∂μ.1
  let d := ∫ q, rightTest β c 0 q ∂μ.1
  let F (q : Config (Site 0 0) n) := leftTest β q - c
  let G (q : Config (Site 0 0) n) := rightTest β c 0 q - d
  have hF : Continuous F := (leftTest_continuous hn β).sub continuous_const
  have hG : Continuous G := (rightTest_continuous β c 0).sub continuous_const
  have hF₀ : (∫ q, F q ∂μ.1) = 0 := by
    unfold F
    rw [integral_sub (compact_integrable (leftTest_continuous hn β)) (integrable_const c)]
    simp [c]
  have hG₀ : (∫ q, G q ∂μ.1) = 0 := by
    unfold G
    rw [integral_sub (compact_integrable (rightTest_continuous β c 0)) (integrable_const d)]
    simp [d]
  refine ⟨F, G, ?_, ?_, ?_, ?_, hF₀, hG₀, ?_⟩
  · refine halfLocal_of_continuous hF {site 0 0, site 0 2} (by decide) (fun _ _ h => ?_)
    unfold F leftTest
    rw [h (site 0 0) (by simp), h (site 0 2) (by simp)]
  · refine halfLocal_of_continuous hG
      {site 0 0, site 0 2, site 1 0, site 1 2, site 0 1, site 0 (-1), site 0 3}
      (by decide) (fun _ _ h => ?_)
    unfold G rightTest rightExponent rightField
    rw [h (site 0 0) (by simp), h (site 0 2) (by simp),
      h (site (0 + 1) 0) (by decide), h (site (0 + 1) 2) (by decide),
      h (site 0 (0 + 1)) (by decide), h (site 0 (0 - 1)) (by decide),
      h (site 0 (2 + 1)) (by decide), h (site 0 (2 - 1)) (by decide)]
  · intro g q
    unfold F
    rw [leftTest_invariant hn β g q]
  · intro g q
    unfold G
    rw [rightTest_invariant β c 0 g q]
  · have hreflect (q : Config (Site 0 0) n) : F (reflect q) = F q := rfl
    have hshift (q : Config (Site 0 0) n) : G (shiftOne q) = rightTest β c 1 q - d := rfl
    have he (q : Config (Site 0 0) n) :
        F (reflect q) * G (shiftOne q) = F q * rightTest β c 1 q - F q * d := by
      rw [hreflect, hshift, mul_sub]
    unfold reflForm
    simp only [Function.comp_apply, he]
    have hA : Integrable (fun q => F q * rightTest β c 1 q) μ.1 :=
      compact_integrable (hF.mul (rightTest_continuous β c 1))
    have hD : Integrable (fun q => F q * d) μ.1 :=
      compact_integrable (hF.mul continuous_const)
    rw [integral_sub hA hD, integral_mul_const, hF₀, zero_mul, sub_zero]
    exact left_right_pairing_pos hβ hμ c

end ReflectionNeighbour

theorem PlaneAngularWitness.proof : PlaneAngularWitness.Stmt := by
  intro n hn
  refine ⟨1, by norm_num, fun β hβ μ hμ => ?_⟩
  exact ReflectionNeighbour.angular_witness (zero_lt_one.trans_le hβ) hμ

end SigmaModel
