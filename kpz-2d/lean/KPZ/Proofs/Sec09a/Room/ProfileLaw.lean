module

public import KPZ.Proofs.Sec09a.Room.Median
public import KPZ.Defs.Sec09a.Setting
public import Mathlib.Probability.IdentDistrib
import KPZ.Proofs.Sec09a.Room.ProfileLimit
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Laws of neighbour profiles

Finite-dimensional time and shear invariance extend to the countable
suprema used in Steps 1 and 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- Equal laws give equal lower medians. -/
public theorem lowerMedian_eq_of_identDistrib {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {F : Ω → ℝ} {G : Ω' → ℝ}
    (h : IdentDistrib F G P Q) : lowerMedian P F = lowerMedian Q G := by
  unfold lowerMedian
  congr 1
  ext z
  change (1 / 2 ≤ P.real (F ⁻¹' Iic z)) ↔ (1 / 2 ≤ Q.real (G ⁻¹' Iic z))
  rw [measureReal_def, measureReal_def, h.measure_mem_eq measurableSet_Iic]

/-- Passing from the laws of finite initial profiles to the law of the
full countable supremum. -/
public theorem iSup_identDistrib_of_finite {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : ℕ → Ω → ℝ} {G : ℕ → Ω' → ℝ}
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (hFb : ∀ ω, BddAbove (range fun i => F i ω)) (hGb : ∀ ω, BddAbove (range fun i => G i ω))
    (h : ∀ n : ℕ, IdentDistrib (fun ω => ⨆ j : Fin (n + 1), F j ω)
      (fun ω => ⨆ j : Fin (n + 1), G j ω) P Q) :
    IdentDistrib (fun ω => ⨆ j, F j ω) (fun ω => ⨆ j, G j ω) P Q := by
  refine ⟨(Measurable.iSup hF).aemeasurable, (Measurable.iSup hG).aemeasurable, ?_⟩
  apply Measure.ext_of_Iic
  intro z
  let V (n : ℕ) (ω : Ω) : ℝ := ⨆ j : Fin (n + 1), F j ω
  let W (n : ℕ) (ω : Ω') : ℝ := ⨆ j : Fin (n + 1), G j ω
  obtain ⟨hV, hVb, hVe⟩ := finite_profile_exhaustion hFb
  obtain ⟨hW, hWb, hWe⟩ := finite_profile_exhaustion hGb
  let E (n : ℕ) := V n ⁻¹' Iic z
  let B (n : ℕ) := W n ⁻¹' Iic z
  have he : (fun ω => ⨆ j, F j ω) ⁻¹' Iic z = ⋂ n, E n := by
    ext ω
    rw [mem_preimage, mem_Iic, ← hVe ω, ciSup_le_iff (hVb ω), mem_iInter]
    rfl
  have hb : (fun ω => ⨆ j, G j ω) ⁻¹' Iic z = ⋂ n, B n := by
    ext ω
    rw [mem_preimage, mem_Iic, ← hWe ω, ciSup_le_iff (hWb ω), mem_iInter]
    rfl
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    (Measurable.iSup (fun j : Fin (n + 1) => hF j)) measurableSet_Iic
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    (Measurable.iSup (fun j : Fin (n + 1) => hG j)) measurableSet_Iic
  have hEa : Antitone E := fun i j hij ω hw => (hV ω hij).trans hw
  have hBa : Antitone B := fun i j hij ω hw => (hW ω hij).trans hw
  rw [Measure.map_apply (Measurable.iSup hF) measurableSet_Iic,
    Measure.map_apply (Measurable.iSup hG) measurableSet_Iic, he, hb,
    hEa.measure_iInter (fun n => (hEm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
    hBa.measure_iInter (fun n => (hBm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  congr 1
  funext n
  exact (h n).measure_mem_eq measurableSet_Iic

/-- Applying the same additive offsets and taking the maximum preserves
the equality in law of two finite height families. -/
public theorem finite_profile_identDistrib {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {n : ℕ} {F : Ω → Fin n → ℝ} {G : Ω' → Fin n → ℝ}
    (h : IdentDistrib F G P Q) (α : Fin n → ℝ) :
    IdentDistrib (fun ω => ⨆ j, F ω j + α j) (fun ω => ⨆ j, G ω j + α j) P Q := by
  exact h.comp (Measurable.iSup fun j => (measurable_pi_apply j).add_const (α j))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The forward height on a shifted interval, with the terminal ends shifted
by a common vector, has the same joint law as the initial profile. -/
public theorem height_family_shear (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {t : ℝ} (ht : 2 ≤ t) (a : ℝ) (e : Plane) {n : ℕ} (x y : Fin n → Plane) :
    IdentDistrib (fun ω j => twoEndedHeight η d v ξ a (a + t) (x j) (y j + e) ω)
      (fun ω j => twoEndedHeight η d v ξ 0 t (x j) (y j) ω) P P := by
  have hl := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ 0 (t⁻¹ • e) a
    n (fun _ => 0) (fun _ => t) x y (fun _ => by linarith)).1
  have he : t • (t⁻¹ • e) = e := by
    rw [smul_smul, mul_inv_cancel₀ (by linarith : t ≠ 0), one_smul]
  simp only [zero_add, zero_smul, add_zero, he, add_comm t a] at hl
  have hm₁ := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a (a + t)
    (by linarith)).2.1
  have hm₂ := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 t
    (by linarith)).2.1
  exact ⟨(Measurable.of_eval fun j => hm₁ (x j) (y j + e)).aemeasurable,
    (Measurable.of_eval fun j => hm₂ (x j) (y j)).aemeasurable, hl⟩

/-- The time-reversed height on a shifted interval, with the terminal ends
of the reversed profile shifted, has the same joint law as the initial profile. -/
public theorem height_family_reverse_shear (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {t : ℝ} (ht : 2 ≤ t) (a : ℝ) (e : Plane) {n : ℕ} (x y : Fin n → Plane) :
    IdentDistrib (fun ω j => twoEndedHeight η d v ξ a (a + t) (y j + e) (x j) ω)
      (fun ω j => twoEndedHeight η d v ξ 0 t (x j) (y j) ω) P P := by
  have hs := height_family_shear (η := η) hξ hd hv ht (-a - t) e x y
  have hr := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ 0 0 0 n
    (fun _ => -a - t) (fun _ => -a) x (fun j => y j + e) (fun _ => by linarith)).2
  have ha : -a - t + t = -a := by ring
  have ha' : -(-a - t) = a + t := by ring
  simp only [ha] at hs
  simp only [neg_neg, ha'] at hr
  have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a (a + t)
    (by linarith)).2.1
  exact ⟨(Measurable.of_eval fun j => hm (y j + e) (x j)).aemeasurable,
    hs.aemeasurable_snd, hr.trans hs.map_eq⟩

end KPZ.Room
