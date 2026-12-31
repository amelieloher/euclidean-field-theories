module

public import KPZ.Statements.Foundations.NoiseCalculus
import KPZ.Proofs.Foundations.Flow.SmoothVersion.Reconstruction
import KPZ.Proofs.Foundations.Flow.SmoothVersion.Derivatives
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth modifications of random fields

Coordinate increments reconstruct continuous versions with integrable envelopes.
Fubini transfers the increment identities to the versions. Continuity then extends
the identities from a countable dense set to every point.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations
open SmoothVersion

private theorem fixed_increment_of_modification
    {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f f' g g' : (Fin N → ℝ) → Ω → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg' : Measurable (Function.uncurry g'))
    (hfEq : ∀ z, f' z =ᵐ[P] f z) (hgEq : ∀ z, g' z =ᵐ[P] g z)
    (i : Fin N) (z : Fin N → ℝ) (h : ℝ)
    (hI : ∀ᵐ ω ∂P, f (z + h • Pi.single i 1) ω - f z ω =
      ∫ θ in (0 : ℝ)..h, g (z + θ • Pi.single i 1) ω) :
    ∀ᵐ ω ∂P, f' (z + h • Pi.single i 1) ω - f' z ω =
      ∫ θ in (0 : ℝ)..h, g' (z + θ • Pi.single i 1) ω := by
  have hm : Measurable (fun s : ℝ × Ω => (z + s.1 • Pi.single i 1, s.2)) :=
    (measurable_const.add (measurable_fst.smul measurable_const)).prodMk measurable_snd
  have hmg : Measurable (fun s : ℝ × Ω => g (z + s.1 • Pi.single i 1) s.2) := hg.comp hm
  have hmg' : Measurable (fun s : ℝ × Ω => g' (z + s.1 • Pi.single i 1) s.2) := hg'.comp hm
  have he : ∀ᵐ ω ∂P, ∀ᵐ θ ∂(volume : Measure ℝ),
      g' (z + θ • Pi.single i 1) ω = g (z + θ • Pi.single i 1) ω :=
    (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P)
      (p := fun θ ω => g' (z + θ • Pi.single i 1) ω = g (z + θ • Pi.single i 1) ω)
      (measurableSet_eq_fun hmg' hmg)).mp
      (Eventually.of_forall fun θ => hgEq _)
  filter_upwards [hfEq (z + h • Pi.single i 1), hfEq z, he, hI] with ω h₁ h₂ h₃ h₄
  have ht := intervalIntegral.integral_congr_ae (a := 0) (b := h) (h₃.mono fun _ heq _ => heq)
  exact (congrArg₂ (· - ·) h₁ h₂).trans (h₄.trans ht.symm)

private theorem all_increments_of_continuous
    {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (G : List (Fin N) → (Fin N → ℝ) → Ω → ℝ)
    (hC : ∀ᵐ ω ∂P, ∀ α : List (Fin N), α.length ≤ m → Continuous (fun z => G α z ω))
    (hI : ∀ α : List (Fin N), α.length < m → ∀ i (z : Fin N → ℝ) (h : ℝ),
      ∀ᵐ ω ∂P, G α (z + h • Pi.single i 1) ω - G α z ω =
        ∫ θ in (0 : ℝ)..h, G (i :: α) (z + θ • Pi.single i 1) ω) :
    ∀ᵐ ω ∂P, ∀ α : List (Fin N), α.length < m → ∀ i (z : Fin N → ℝ) (h : ℝ),
      G α (z + h • Pi.single i 1) ω - G α z ω =
        ∫ θ in (0 : ℝ)..h, G (i :: α) (z + θ • Pi.single i 1) ω := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ((Fin N → ℝ) × ℝ)
  have : Countable S := hSc.to_subtype
  have he : ∀ᵐ ω ∂P, ∀ α : List (Fin N), α.length < m → ∀ i : Fin N, ∀ u : S,
      G α (u.1.1 + u.1.2 • Pi.single i 1) ω - G α u.1.1 ω =
        ∫ θ in (0 : ℝ)..u.1.2, G (i :: α) (u.1.1 + θ • Pi.single i 1) ω := by
    refine ae_all_iff.2 fun α => ?_
    by_cases hα : α.length < m
    · exact (ae_all_iff.2 fun i => ae_all_iff.2 fun u : S => hI α hα i u.1.1 u.1.2).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hα h).elim
  filter_upwards [hC, he] with ω hc he
  intro α hα i z h
  let l (u : (Fin N → ℝ) × ℝ) := G α (u.1 + u.2 • Pi.single i 1) ω - G α u.1 ω
  let r (u : (Fin N → ℝ) × ℝ) := ∫ θ in (0 : ℝ)..u.2, G (i :: α) (u.1 + θ • Pi.single i 1) ω
  have hl : Continuous l :=
    ((hc α hα.le).comp (continuous_fst.add (continuous_snd.smul continuous_const))).sub
      ((hc α hα.le).comp continuous_fst)
  have hr : Continuous r := by
    unfold r
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_snd
    exact (hc (i :: α) (by simp only [List.length_cons]; omega)).comp
      (continuous_fst.fst.add (continuous_snd.smul continuous_const))
  have hs : S ⊆ {u | l u = r u} := fun u hu => he α hα i ⟨u, hu⟩
  exact closure_minimal hs (isClosed_eq hl hr) (hSd (z, h))

private def words (N m : ℕ) : Finset (List (Fin N)) :=
  (Finset.range (m + 1)).biUnion fun k => Finset.univ.image (@List.ofFn (Fin N) k)

private theorem mem_words {N m : ℕ} (α : List (Fin N)) :
    α ∈ words N m ↔ α.length ≤ m := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ hk
  · intro h
    exact ⟨α.length, Nat.lt_succ_of_le h, α.get, List.ofFn_get α⟩

/-- A random field with jointly measurable coordinate derivatives has a smooth modification
with the asserted supremum moment bound. -/
public theorem smoothVersion : SmoothVersion.Stmt := by
  classical
  intro N m p L hp hL
  let D : ℝ := (N + 1 : ℝ) ^ m
  let T : ℝ := Real.exp L ^ N * (Measure.pi (fun _ : Fin N => anchorMeasure)).real univ
  let S := words N m
  let C := (D * T) * (S.card : ℝ) ^ p⁻¹
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 ≤ T := mul_nonneg (by positivity) measureReal_nonneg
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hD hT) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨C, ?_⟩
  intro Ω _ P _ K A hA hK hM hI
  obtain ⟨G, H, hG, hH, hH₀, hEq, hCont, hMom⟩ :=
    reconstruct_fields hp hL.le hA hK hM hI
  have hPath : ∀ᵐ ω ∂P, ∀ α : List (Fin N), α.length ≤ m →
      Continuous (fun z => G α z ω) ∧ ∀ z ∈ Icc (0 : Fin N → ℝ) (fun _ => L),
        |G α z ω| ≤ H α ω := by
    apply ae_all_iff.2
    intro α
    by_cases hα : α.length ≤ m
    · exact (hCont α hα).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hα h).elim
  have hGI := all_increments_of_continuous G (hPath.mono fun _ h α hα => (h α hα).1)
    (fun α ha i z h => fixed_increment_of_modification (hK _) (hG _) (hEq α ha.le)
      (hEq (i :: α) (by simp only [List.length_cons]; omega)) i z h
      (hI α (by omega) i z h))
  have hDeriv : ∀ᵐ ω ∂P, ContDiff ℝ m (fun z => G [] z ω) ∧
      ∀ k ≤ m, ∀ z (B : ℝ), 0 ≤ B →
        (∀ α : List (Fin N), α.length ≤ m → |G α z ω| ≤ B) →
        ‖iteratedFDeriv ℝ k (fun z => G [] z ω) z‖ ≤ (N + 1 : ℝ) ^ k * B := by
    filter_upwards [hPath, hGI] with ω hω hωI
    exact derivatives_of_increments (fun α z => G α z ω) (fun α hα => (hω α hα).1) hωI
  let Kt (ω : Ω) (z : Fin N → ℝ) := G [] z ω
  refine ⟨Kt, (hG []).comp measurable_swap, hEq [] (Nat.zero_le m), hDeriv.mono fun _ h => h.1, ?_⟩
  let Q (ω : Ω) := ∑ α ∈ S, H α ω ^ p
  have hQ (ω : Ω) : 0 ≤ Q ω := Finset.sum_nonneg fun α _ => Real.rpow_nonneg (hH₀ α ω) _
  have hbound : ∀ᵐ ω ∂P,
      (⨆ z ∈ Icc (0 : Fin N → ℝ) (fun _ => L), ⨆ i ∈ Finset.range (m + 1),
          ‖iteratedFDeriv ℝ i (Kt ω) z‖ₑ) ^ p ≤
        ENNReal.ofReal (D ^ p) * ∑ α ∈ S, ENNReal.ofReal (H α ω ^ p) := by
    filter_upwards [hPath, hDeriv] with ω hω hDiff
    let B := Q ω ^ p⁻¹
    have hB : 0 ≤ B := Real.rpow_nonneg (hQ ω) _
    have hBp : B ^ p = Q ω := Real.rpow_inv_rpow (hQ ω) hp₀.ne'
    have hHB (α : List (Fin N)) (hα : α.length ≤ m) : H α ω ≤ B := by
      apply (Real.rpow_le_rpow_iff (hH₀ α ω) hB hp₀).1
      rw [hBp]
      exact Finset.single_le_sum (f := fun β => H β ω ^ p)
        (fun β _ => Real.rpow_nonneg (hH₀ β ω) _) ((mem_words α).2 hα)
    have hsup : (⨆ z ∈ Icc (0 : Fin N → ℝ) (fun _ => L), ⨆ i ∈ Finset.range (m + 1),
          ‖iteratedFDeriv ℝ i (Kt ω) z‖ₑ) ≤ ENNReal.ofReal (D * B) := by
      refine iSup_le fun z => iSup_le fun hz => iSup_le fun i => iSup_le fun hi => ?_
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      refine (hDiff.2 i him z B hB (fun α hα => ((hω α hα).2 z hz).trans (hHB α hα))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg N)) him) hB
    refine (ENNReal.rpow_le_rpow hsup hp₀.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD hB) hp₀.le,
      Real.mul_rpow hD hB, hBp, ENNReal.ofReal_mul (Real.rpow_nonneg hD _)]
    congr 1
    exact ENNReal.ofReal_sum_of_nonneg fun α _ => Real.rpow_nonneg (hH₀ α ω) _
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (D ^ p) * ∑ α ∈ S, ENNReal.ofReal (H α ω ^ p) ∂P :=
      lintegral_mono_ae hbound
    _ = ENNReal.ofReal (D ^ p) * ∑ α ∈ S, ∫⁻ ω, ENNReal.ofReal (H α ω ^ p) ∂P := by
      have hm (α : List (Fin N)) : Measurable (fun ω => ENNReal.ofReal (H α ω ^ p)) :=
        ((hH α).pow_const p).ennreal_ofReal
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun α _ => hm α),
        lintegral_finsetSum _ fun α _ => hm α]
    _ ≤ ENNReal.ofReal (D ^ p) * ∑ _α ∈ S, ENNReal.ofReal ((T * A) ^ p) := by
      gcongr with α hα
      exact hMom α ((mem_words α).1 hα)
    _ = ENNReal.ofReal ((C * A) ^ p) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (mul_nonneg hT hA) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hD _)]
      simp only [Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Real.mul_rpow hC hA, Real.mul_rpow hT hA]
      unfold C
      rw [Real.mul_rpow (mul_nonneg hD hT) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        Real.mul_rpow hD hT, Real.rpow_inv_rpow (Nat.cast_nonneg _) hp₀.ne']
      ring

end KPZ.Foundations
