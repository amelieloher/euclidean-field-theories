module

public import SigmaModel.Proofs.Cost.LabelTwo.StageBounds

/-! Linearity of the microscopic pairing over the separated stages and remainder,
L4880–L4899. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelTwo

open FormCalc

variable {n R : ℕ} [NeZero R] {β : ℝ} {Q : Finset (Site R R)} {m r : ℝ}
local notation "G" => Site R R
local notation "Ω" => Config G n
local notation "ν" => torusLaw β R R n

/-- Pairing for a fixed pair of rotation matrices. -/
@[expose] noncomputable def PairTest.planePair (T : PairTest n R β r m Q)
    (τ σ : Bg.RotPlane n) (f : G → G → Ω → ℝ) : ℝ :=
  costBoxPairing β Q T.weight
    (orderedPairField (planeGen τ.1.1 τ.1.2) (planeGen σ.1.1 σ.1.2) f) T.test

theorem PairTest.planePair_sum (T : PairTest n R β r m Q) (hn : 0 < n)
    (τ σ : Bg.RotPlane n) {ι : Type} (s : Finset ι) (f : ι → G → G → Ω → ℝ)
    (hf : ∀ a ∈ s, ∀ x y, Measurable (f a x y))
    (hLp : ∀ a ∈ s, ∀ x y, MemLp (f a x y) 2 ν) :
    T.planePair τ σ (fun x y η => ∑ a ∈ s, f a x y η) =
      ∑ a ∈ s, T.planePair τ σ (f a) := by
  let U (a : ι) := orderedPairField (planeGen τ.1.1 τ.1.2) (planeGen σ.1.1 σ.1.2) (f a)
  have he : orderedPairField (planeGen τ.1.1 τ.1.2) (planeGen σ.1.1 σ.1.2)
      (fun x y η => ∑ a ∈ s, f a x y η) =
        fun η I => ∑ a ∈ s, U a η I := by
    funext η I
    simp only [orderedPairField, U, Finset.sum_mul, Finset.sum_sub_distrib]
  unfold PairTest.planePair
  rw [he]
  exact T.pairing_sum hn s U
    (fun a ha => orderedPairField_measurable _ _ _ (hf a ha))
    (fun a ha => orderedPairField_memLp τ σ _ (hf a ha) (hLp a ha))

theorem PairTest.planePair_add (T : PairTest n R β r m Q) (hn : 0 < n)
    (τ σ : Bg.RotPlane n) (f g : G → G → Ω → ℝ)
    (hf : ∀ x y, Measurable (f x y)) (hg : ∀ x y, Measurable (g x y))
    (hLp : ∀ x y, MemLp (f x y) 2 ν) (hLp' : ∀ x y, MemLp (g x y) 2 ν) :
    T.planePair τ σ (fun x y η => f x y η + g x y η) =
      T.planePair τ σ f + T.planePair τ σ g := by
  have h := T.planePair_sum hn τ σ (Finset.univ : Finset (Fin 2)) ![f, g]
    (by intro i _; fin_cases i <;> assumption)
    (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

variable {L J k : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
variable {q acc C : ℝ} {Q' inner : Finset (Site (t 0) (t 0))}
variable (D : CopyData n L J k φ t β q acc C Q' inner)

/-- Triangle inequality after the coefficient telescope. -/
theorem CopyData.pairing_decomposition (T : PairTest n (t 0) β r m Q')
    (hq : 2 ≤ q) (τ σ : Bg.RotPlane n) :
    |T.planePair τ σ D.raw| ≤ |T.planePair τ σ D.remainder| +
      ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (i + 1),
        |T.planePair τ σ (D.stage i l)| := by
  have : IsProbabilityMeasure (torusLaw β (t 0) (t 0) n) :=
    isProbabilityMeasure_torusLaw D.dimension β _ _
  have hq' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have hs (i : ℕ) (hi : i ∈ Finset.range (k + 1)) (l : ℕ)
      (hl : l ∈ Finset.range (i + 1)) :
      ∀ x y, Measurable (D.stage i l x y) ∧
        MemLp (D.stage i l x y) 2 (torusLaw β (t 0) (t 0) n) := by
    intro x y
    have hil : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact ⟨(D.stage_control hil hik x y).1,
      (D.stage_control hil hik x y).2.1.mono_exponent hq'⟩
  have hr (x y : Site (t 0) (t 0)) : Measurable (D.remainder x y) ∧
      MemLp (D.remainder x y) 2 (torusLaw β (t 0) (t 0) n) :=
    ⟨(D.remainder_control x y).1, (D.remainder_control x y).2.1.mono_exponent hq'⟩
  let f (i : ℕ) (x y : Site (t 0) (t 0)) (η : Config (Site (t 0) (t 0)) n) :=
    ∑ l ∈ Finset.range (i + 1), D.stage i l x y η
  have hf (i : ℕ) (hi : i ∈ Finset.range (k + 1)) (x y : Site (t 0) (t 0)) :
      Measurable (f i x y) ∧ MemLp (f i x y) 2 (torusLaw β (t 0) (t 0) n) :=
    ⟨Finset.measurable_sum _ (fun l hl => (hs i hi l hl x y).1),
      memLp_finsetSum _ (fun l hl => (hs i hi l hl x y).2)⟩
  have he : D.raw = fun x y η => D.remainder x y η + ∑ i ∈ Finset.range (k + 1), f i x y η :=
    funext fun x => funext fun y => funext fun η => D.decompose x y η
  rw [he, T.planePair_add D.dimension τ σ D.remainder _
    (fun x y => (hr x y).1)
    (fun x y => Finset.measurable_sum _ (fun i hi => (hf i hi x y).1))
    (fun x y => (hr x y).2)
    (fun x y => memLp_finsetSum _ (fun i hi => (hf i hi x y).2))]
  rw [T.planePair_sum D.dimension τ σ (Finset.range (k + 1)) f
    (fun i hi x y => (hf i hi x y).1) (fun i hi x y => (hf i hi x y).2)]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [show T.planePair τ σ (f i) = ∑ l ∈ Finset.range (i + 1),
    T.planePair τ σ (D.stage i l) from T.planePair_sum D.dimension τ σ _
      (D.stage i) (fun l hl x y => (hs i hi l hl x y).1)
      (fun l hl x y => (hs i hi l hl x y).2)]
  exact Finset.abs_sum_le_sum_abs _ _

end SigmaModel.CostLabelTwo
