module

public import SigmaModel.Proofs.Mob.ResponseUpper.Duality
public import SigmaModel.Proofs.Mob.ResponseUpper.Geometry
public import SigmaModel.Proofs.Mob.ResponseUpper.Wave
public import SigmaModel.Proofs.FormCalc.Cutoffs.CutoffFamily
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import SigmaModel.Proofs.Tools.SphereBasics.Box

/-! The closed-form localisation estimate for torus waves, L5671–L5680. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobResponseUpperTools

open FormCalc

noncomputable section

variable {n R : ℕ} [NeZero R]

omit [NeZero R] in
private theorem bond_neighbors {x y : Site R R}
    (h : bondCount (id : Site R R → Site R R) x y ≠ 0) :
    ∃ i : Fin 2, y = x + step R R i ∨ x = y + step R R i := by
  by_contra! hn
  apply h
  unfold bondCount
  apply Finset.sum_eq_zero
  intro i _
  simp [(hn i).1, (hn i).2]

private theorem weighted_bond_row {β r : ℝ} (hβ : 0 < β) (x : Site R R) :
    ∑ y, |β * bondCount id x y *
      ((Real.sqrt (β / r ^ 2))⁻¹ * (Real.sqrt (β / r ^ 2))⁻¹)| ≤ 4 * r ^ 2 := by
  by_cases hr : r = 0
  · simp [hr]
  have hz : 0 < β / r ^ 2 := div_pos hβ (sq_pos_of_ne_zero hr)
  have he : β * ((Real.sqrt (β / r ^ 2))⁻¹ * (Real.sqrt (β / r ^ 2))⁻¹) =
      r ^ 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hz.le]
    field_simp
  have he' (y : Site R R) :
      |β * bondCount id x y *
        ((Real.sqrt (β / r ^ 2))⁻¹ * (Real.sqrt (β / r ^ 2))⁻¹)| =
      r ^ 2 * bondCount id x y := by
    rw [show β * bondCount id x y *
        ((Real.sqrt (β / r ^ 2))⁻¹ * (Real.sqrt (β / r ^ 2))⁻¹) =
        (β * ((Real.sqrt (β / r ^ 2))⁻¹ * (Real.sqrt (β / r ^ 2))⁻¹)) *
          bondCount id x y by ring, he]
    exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (Tools.bondCount_nonneg id x y))
  simp_rw [he', ← Finset.mul_sum]
  calc
    _ ≤ r ^ 2 * 4 := mul_le_mul_of_nonneg_left
      (Tools.bondCount_row_le_four id Function.injective_id x) (sq_nonneg _)
    _ = _ := by ring

/-- The normalized label cutoff estimate on the full torus. -/
theorem torus_localisation (hn : 3 ≤ n) {β r δ : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hδ : 0 ≤ δ) (φ : Site R R → Site R R → ℝ)
    (hφ : ∀ x, ∑ a, φ a x ^ 2 = 1)
    (hedge : ∀ x (i : Fin 2), ∑ a, (φ a (x + step R R i) - φ a x) ^ 2 ≤ δ) :
    let ν := torusLaw β R R n
    let G := hodgeGraph ℂ ν (fun _ => (Real.sqrt (β / r ^ 2))⁻¹) 0
    ∀ V ∈ G, ∃ Z : Site R R → WithLp 2 (FormSp ℂ ν 1 × PairSp ℂ ν 0),
      (∀ a, Z a ∈ G ∧ IsLabelMul (fun l => φ a (l 0)) V.fst (Z a).fst) ∧
      (∑ a, ‖Z a‖ ^ 2 ≤ (1 + 2 * δ * r ^ 2) * ‖V‖ ^ 2) := by
  obtain ⟨d, hd⟩ := (Bg.LawInstances.proof n R R (by omega) β).2
  rw [hd]
  let c := bondCount (id : Site R R → Site R R)
  let sp : Site R R → ℝ := fun _ => (Real.sqrt (β / r ^ 2))⁻¹
  let Φ : Site R R → (Fin 1 → Site R R) → ℝ := fun a l => φ a (l 0)
  have hsym : ∀ a (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → Site R R),
      Φ a (l ∘ σ) = Φ a l := by
    intro a σ l
    have h : σ 0 = 0 := Subsingleton.elim _ _
    simp [Φ, h]
  have hdiff : ∀ x y (l : Fin 0 → Site R R), c x y ≠ 0 →
      ∑ a, cutoffDiff (Φ a) x y l ^ 2 ≤ δ := by
    intro x y l h
    obtain ⟨i, hi | hi⟩ := bond_neighbors h
    · rw [hi]
      simp only [cutoffDiff, Φ, Fin.cons_zero]
      calc
        _ = ∑ a, (φ a (x + step R R i) - φ a x) ^ 2 :=
          Finset.sum_congr rfl fun a _ => by ring
        _ ≤ δ := hedge x i
    · rw [hi]
      exact hedge y i
  intro ν G V hV
  obtain ⟨Z, hZ, _, hE⟩ :=
    FormCalc.CutoffFamily.proof ℂ (Site R R) n 0 (by omega) β c (fun _ => 0)
      (fun _ => d) ∅ (Tools.bondCount_symm id) contDiff_const (by simp)
      sp (fun _ => inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
      (Site R R) Φ hsym (by simp) 1 δ (4 * r ^ 2) zero_le_one hδ
      (fun l => (hφ (l 0)).le) hdiff (weighted_bond_row hβ) V hV
  refine ⟨Z, hZ, ?_⟩
  have h := hE (fun l => hφ (l 0))
  norm_num only [Nat.cast_zero, zero_add, one_mul] at h
  refine h.trans ?_
  have hf : ‖V.fst‖ ^ 2 ≤ ‖V‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le _ _) 2
  have hd' : 0 ≤ δ * (4 * r ^ 2) / 2 := by positivity
  calc
    _ ≤ ‖V‖ ^ 2 + (δ * (4 * r ^ 2) / 2) * ‖V‖ ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hf hd') _
    _ = _ := by
      generalize ‖V‖ ^ 2 = a
      ring

private theorem normalized_cutoff_sq {S : ℝ} (hS : 0 < S)
    (χ : Site R R → Site R R → ℝ) (hχ : ∀ x, ∑ a, χ a x ^ 2 = S) (x : Site R R) :
    ∑ a, (χ a x / Real.sqrt S) ^ 2 = 1 := by
  simp_rw [div_pow, Real.sq_sqrt hS.le, ← Finset.sum_div, hχ, div_self hS.ne']

private theorem normalized_cutoff_edge {S D r : ℝ} (hS : 0 < S)
    (χ : Site R R → Site R R → ℝ) (s : ℕ)
    (hχ : ∀ x (i : Fin 2), ∑ a, (χ a (x + step R R i) - χ a x) ^ 2 ≤ D * s / r)
    (x : Site R R) (i : Fin 2) :
    ∑ a, (χ a (x + step R R i) / Real.sqrt S - χ a x / Real.sqrt S) ^ 2 ≤
      D * s / r / S := by
  simp_rw [← sub_div, div_pow, Real.sq_sqrt hS.le, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hχ x i) hS.le

private theorem wave_cutoff_pair {ν : Measure (Config (Site R R) n)} [IsFiniteMeasure ν]
    (j : Fin n) (f : Site R R → ℂ) (χ : Site R R → Site R R → ℝ)
    (scale S : ℝ) (_hS : 0 < S) :
    ∀ᵐ q ∂ν, ∀ a (I : Idx (Site R R) n 1),
      ((scale / Real.sqrt S : ℝ) : ℂ) *
          (waveForm ν j (fun x => (χ a x : ℂ) * f x)).val q I =
        ((χ a (I 0).1 / Real.sqrt S : ℝ) : ℂ) *
          (waveForm ν j (fun x => (scale : ℂ) * f x)).val q I := by
  have hU := waveForm_class ν j (fun x => (scale : ℂ) * f x)
  have hT := ae_all_iff.mpr (fun a => waveForm_class ν j (fun x => (χ a x : ℂ) * f x))
  filter_upwards [hU, hT] with q hu ht
  intro a I
  change (waveForm ν j (fun x => (scale : ℂ) * f x)).val q = _ at hu
  change ∀ a : Site R R,
    (waveForm ν j (fun x => (χ a x : ℂ) * f x)).val q = _ at ht
  rw [hu, ht a]
  simp only [arr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
    inv_one, PiLp.toLp_apply, waveCLM_frame, Complex.ofReal_div]
  field_simp

/-- Localization of the response of a linear observable by a finite translate family. -/
theorem wave_localisation (hn : 3 ≤ n) {β r S D : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hS : 0 < S) (hD : 0 ≤ D) (s : ℕ)
    (χ : Site R R → Site R R → ℝ) (hχ : ∀ x, ∑ a, χ a x ^ 2 = S)
    (hedge : ∀ x (i : Fin 2), ∑ a, (χ a (x + step R R i) - χ a x) ^ 2 ≤ D * s / r)
    (j : Fin n) (f : Site R R → ℂ) (scale : ℝ) :
    let ν := torusLaw β R R n
    let z := β / r ^ 2
    responseMin ν (fun q => ∑ x, ((scale : ℂ) * f x) * ((q x : Amb n) j : ℂ)) z ≤
      (scale ^ 2 / S) * (1 + 2 * (D * s / r / S) * r ^ 2) *
        ∑ a, responseMin ν (fun q => ∑ x, ((χ a x : ℂ) * f x) *
          ((q x : Amb n) j : ℂ)) z := by
  intro ν z
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw (by omega) β R R
  let G := hodgeGraph ℂ ν (fun _ => (Real.sqrt z)⁻¹) 0
  let U := waveForm ν j (fun x => (scale : ℂ) * f x)
  let T := fun a => waveForm ν j (fun x => (χ a x : ℂ) * f x)
  let V := minPair G U
  let δ := D * s / r / S
  let φ := fun a x => χ a x / Real.sqrt S
  have hz : 0 < z := by dsimp [z]; positivity
  have hφ := normalized_cutoff_sq hS χ hχ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hde := normalized_cutoff_edge hS χ s hedge
  have hV : V ∈ G := FormCalc.Response.minPair_mem
    (E := FormSp ℂ ν 1) (F := PairSp ℂ ν 0) G U
  obtain ⟨Z, hZ, hE⟩ := torus_localisation hn hβ hr hδ φ hφ hde V hV
  have hpair := partition_pairing U V.fst T (fun a => (Z a).fst)
    (scale / Real.sqrt S) φ hφ (wave_cutoff_pair j f χ scale S hS) (fun a => (hZ a).2)
  have h := projection_sum_bound G U T Z (scale / Real.sqrt S) (1 + 2 * δ * r ^ 2)
    (by positivity) (fun a => (hZ a).1) hpair hE
  simp only [div_pow, Real.sq_sqrt hS.le] at h
  simp_rw [wave_response ν j _ hz]
  exact h

end

end SigmaModel.MobResponseUpperTools



