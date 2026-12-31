module

public import SigmaModel.Proofs.FieldLimit.IncrementValues.Profiles
public import SigmaModel.Proofs.Field.Reverse.TorusHeat

/-! Stationarity and anchor increments for FieldIncrementValues, L8143. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldIncrementValuesAux

/-- The one-time marginal follows from the stationary window identity. -/
theorem stationary_map {n R : ℕ} [NeZero R] {β : ℝ} (hn : 3 ≤ n) (hR : 3 ≤ R)
    (hβ : 0 < β) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ≥0 → Ω → Config (Site R R) n}
    (hq : IsLangevin β R P q) (s : ℝ≥0) : P.map (q s) = torusLaw β R R n := by
  have := isProbabilityMeasure_torusLaw (show 0 < n by omega) β R R
  obtain ⟨V, Q, hV, hF, hQ, hgen⟩ := FieldReverse.exists_torus_transition hn hR hβ
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h := FieldReverse.real_window_law hn hR hβ hq hQ s [(0, f)]
  simp only [FieldReverse.realPath, FieldReverse.realIter, mul_one, hF.c0.zero,
    one_apply_eq_self] at h
  rw [integral_map (hq.measurable s).aemeasurable f.continuous.aestronglyMeasurable]
  exact h

/-- The anchored pairing is a zero-mass test at time t plus one anchor increment. -/
theorem anchored_value_eq {n R : ℕ} [NeZero R] (β r B : ℝ) {h f : E2 → ℝ}
    (hh : Integrable h) (hf : Integrable f)
    (q : ℝ≥0 → Config (Site R R) n) (t : ℝ) :
    let c := ∫ x, f x
    let g := fun x => f x - c * h x
    fieldAnchoredValue β r B h f q t =
      fieldSpinValue β r B g (q ((t * pointTime β r).toNNReal)) +
        c • (fieldSpinValue β r B h (q ((t * pointTime β r).toNNReal)) -
          fieldSpinValue β r B h (q 0)) := by
  let c := ∫ x, f x
  let d := Real.sqrt (β / mobilityScale n β B)
  let τ := (t * pointTime β r).toNNReal
  let F (x : E2) : Amb n := d • (q τ (rescaledSite R r x) : Amb n)
  let a := fieldSpinValue β r B h (q 0)
  have ht : (t * r ^ 2 / β).toNNReal = τ := by dsimp [τ, pointTime]; ring_nf
  have hanc : anchor β r B h q = a := by simp [a, anchor, fieldSpinValue, rescaledField]
  have hi := integrable_spin hf r d (q τ)
  have hj := integrable_spin hh r d (q τ)
  change fieldAnchoredValue β r B h f q t =
    fieldSpinValue β r B (fun x => f x - c * h x) (q τ) +
      c • (fieldSpinValue β r B h (q τ) - a)
  unfold fieldAnchoredValue anchoredField
  rw [hanc]
  have he (x : E2) : rescaledField β r B q t x = F x := by
    unfold rescaledField
    rw [ht]
  simp_rw [he, smul_sub]
  rw [integral_sub hi (hf.smul_const _), integral_smul_const]
  unfold fieldSpinValue rescaledField
  change (∫ x, f x • F x) - c • a =
    (∫ x, (f x - c * h x) • F x) + (c • (∫ x, h x • F x) - c • a)
  simp_rw [sub_smul, mul_smul]
  have hj' : Integrable (fun x => c • h x • F x) := hj.smul c
  rw [integral_sub hi hj', integral_smul]
  abel

/-- Summing short increments controls a fixed finite time interval. -/
theorem long_increment {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (F : ℝ → Ω → E) (K T : ℝ) (hK : 0 ≤ K) (hT : 0 < T)
    (hshort : ∀ t δ : ℝ, 0 ≤ t → 0 < δ → δ ≤ 1 →
      eLpNorm (F (t + δ) - F t) p P ≤ ENNReal.ofReal K) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      eLpNorm (F t - F 0) p P ≤ ENNReal.ofReal ((⌈T⌉₊ : ℝ) * K) := by
  intro t ht
  by_cases h : t = 0
  · simp [h]
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
  let N := ⌈T⌉₊
  have hN : T ≤ (N : ℝ) := Nat.le_ceil _
  have hNp : 0 < (N : ℝ) := hT.trans_le hN
  let δ := t / N
  have hδ : 0 < δ := div_pos ht' hNp
  have hδ1 : δ ≤ 1 := (div_le_iff₀ hNp).2 (by simpa using ht.2.trans hN)
  have hs (i : ℕ) : eLpNorm (F ((i : ℝ) * δ) - F 0) p P ≤
      ENNReal.ofReal ((i : ℝ) * K) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi := hshort ((i : ℝ) * δ) δ (by positivity) hδ hδ1
      have he : ((i + 1 : ℕ) : ℝ) * δ = (i : ℝ) * δ + δ := by push_cast; ring
      rw [he]
      calc
        _ = eLpNorm ((F ((i : ℝ) * δ) - F 0) +
            (F ((i : ℝ) * δ + δ) - F ((i : ℝ) * δ))) p P := by congr 1; abel
        _ ≤ ENNReal.ofReal ((i : ℝ) * K) + ENNReal.ofReal K :=
          (eLpNorm_add_le hp).trans (add_le_add ih hi)
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) hK]; push_cast; ring_nf
  have hfinal := hs N
  have he : (N : ℝ) * δ = t := by dsimp [δ]; field_simp
  rwa [he] at hfinal

end SigmaModel.FieldIncrementValuesAux
