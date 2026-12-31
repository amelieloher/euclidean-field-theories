module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# GraphsBound: the inputs (the seeds, the input forms, the outputs as forms)

* `seed_bound` and its tools, `abs_le_of_decay`, `toForm_basis`, `norm_toForm_le`, `toForm_sub`: copied from
  `GraphsTorus/Inputs.lean`;
* `kernANorm_mono`, `kernANorm_ite`, `kernANorm_form`, `fineSlots_of_eq_inl/inr`: copied from
  `Vertices/NormBasic.lean`, `Vertices/PerForm.lean`;
* new: `wnorm_toForm_le` (the norm of a form by the norm of its coordinate kernel at the coarse positions `b y`),
  `seedZ_sub` (the seeds of two families of input forms differ by the part of the forms).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.GraphsBound

open YMFlow YMFlow.M2

variable {N : ℕ}

section generic

variable {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}

end generic

/-! ## The outputs as forms -/

/-! ## The seeds of two families of input forms -/

theorem fineSlots_sub (b : ℕ) {d : ℕ} (F F' : Form N d) (s : Fin d → MSlot (FineZ b) (Link ℤ) N) :
    fineSlots (Co := Link ℤ) ((F - F').fineCoordZ b) s =
      fineSlots (Co := Link ℤ) (F.fineCoordZ b) s - fineSlots (Co := Link ℤ) (F'.fineCoordZ b) s := by
  unfold fineSlots
  split_ifs
  · rfl
  · rw [sub_zero]

theorem seedZ_sub {ε : ℝ} (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G G' : ℕ → (l : ℕ) → Form N l)
    (i d : ℕ) : (fun s => seedZ K H q G i d s - seedZ K H q G' i d s) = fun s =>
      if 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0 ∧ (i + 2 - d) / 2 ≤ q then
        (d.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ)
          ((G ((i + 2 - d) / 2) d - G' ((i + 2 - d) / 2) d).fineCoordZ K.b) s else 0 := by
  funext s
  simp only [seedZ, heatSeed]
  split_ifs <;> first | (rw [fineSlots_sub]; ring) | ring

/-- The seeds of two families of input forms which are `δ`-close up to the weight `j₀`. -/
theorem seed_diff_le {ε : ℝ} (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G G' : ℕ → (l : ℕ) → Form N l)
    {r ν : ℝ} (hr : 0 ≤ r) (hrν : r ≤ ν) {j₀ n : ℕ} (hj₀ : j₀ ≤ n) {δ : ℝ≥0∞}
    (hG : ∀ h' ≤ q, ∀ l', 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 → l' + 2 * h' - 2 ≤ j₀ →
      (G h' l' - G' h' l').wnorm ν ≤ δ) {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j₀) (d : ℕ) :
    kernANorm (posZ K.b) r (fun s => seedZ K H q G i d s - seedZ K H q G' i d s) ≤
      ENNReal.ofReal ((((Fintype.card (LieIdx N) : ℕ) : ℝ) + 1) ^ (n + 2)) * δ := by
  rw [seedZ_sub]
  by_cases hc : 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0 ∧ (i + 2 - d) / 2 ≤ q
  · simp only [if_pos hc]
    refine (Lib.Resolvent.kernANorm_form K.b r _).trans (mul_le_mul' ?_ ?_)
    · set D : ℝ := ((Fintype.card (LieIdx N) : ℕ) : ℝ)
      have hD : 0 ≤ D := Nat.cast_nonneg _
      rw [show (Fintype.card (LieIdx N) : ℝ≥0∞) = ENNReal.ofReal D by simp [D],
        ← ENNReal.ofReal_pow hD]
      exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hD (by linarith) d).trans
        (pow_le_pow_right₀ (by linarith) (by omega)))
    · exact (Lib.OneStep.wnorm_mono_rate hr hrν _).trans (hG _ hc.2.2.2 d hc.1 (by omega) (by omega))
  · simp only [if_neg hc]
    rw [show (fun _ : Fin d → MSlot (FineZ K.b) (Link ℤ) N => (0 : ℝ)) = 0 from rfl, Lib.Resolvent.kernANorm_zero]
    exact zero_le
