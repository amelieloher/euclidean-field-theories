module

public import YMFlow.Paper.Defs.S8
import YMFlow.Lib.Gaussian.Gaussian02

/-!
# GraphsChange: which seeds the kernels of the recursion read
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.GraphsChange

open YMFlow

variable {N : ℕ} {Fi Co : Type}

/-- `heatStep` at weight `j`, time `k` and degree `d` reads the seed of weight `j` in degree `d + 2k` and `prev` at
`1 ≤ i < j` only. -/
theorem heatStep_congr (Γ : Fi → Fi → ℝ) {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d} {j m : ℕ}
    {prev prev' : (i : ℕ) → i < j → ℕ → (d : ℕ) → MKern Fi Co N d}
    (hY : ∀ d, m ≤ d → Y j d = Y' j d) (hp : ∀ i (hi : i < j), 1 ≤ i → prev i hi = prev' i hi) :
    ∀ k d, m ≤ d + 2 * k → heatStep Γ Y j prev k d = heatStep Γ Y' j prev' k d := by
  intro k
  induction k with
  | zero => intro d hd; simp only [heatStep, hY d (by omega)]
  | succ k ih =>
    intro d hd
    have hq : heatQuad Γ j prev k d = heatQuad Γ j prev' k d := by
      funext s
      unfold heatQuad
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hi
      · rw [hp i i.isLt hi, hp (j - i) (by omega) (by omega)]
      · rfl
    funext s
    simp only [heatStep, ih (d + 2) (by omega), hq]

theorem heatU_congr_low (Γ : Fi → Fi → ℝ) {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d} (m : ℕ)
    (hY : ∀ i, 1 ≤ i → i ≤ m → Y i = Y' i) : ∀ i, 1 ≤ i → i ≤ m → heatU Γ Y i = heatU Γ Y' i := by
  induction m with
  | zero => intro i h1 h2; omega
  | succ m ih =>
    intro i h1 h2
    have ih' := ih (fun i a b => hY i a (by omega))
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact ih' i h1 (by omega)
    · rw [Lib.Gaussian.heatU_eq, Lib.Gaussian.heatU_eq Γ Y']
      funext k d
      exact heatStep_congr Γ (m := 0) (fun d _ => by rw [hY i h1 h2])
        (fun i' hi' h1' => ih' i' h1' (by omega)) k d (Nat.zero_le _)

theorem heatU_congr_top (Γ : Fi → Fi → ℝ) {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d} {j m : ℕ}
    (hlow : ∀ i, 1 ≤ i → i < j → Y i = Y' i) (htop : ∀ d, m ≤ d → Y j d = Y' j d) :
    ∀ k d, m ≤ d + 2 * k → heatU Γ Y j k d = heatU Γ Y' j k d := by
  intro k d hd
  rw [Lib.Gaussian.heatU_eq, Lib.Gaussian.heatU_eq Γ Y']
  exact heatStep_congr Γ htop (fun i hi h1 => heatU_congr_low Γ (j - 1)
    (fun i' a b => hlow i' a (by omega)) i h1 (by omega)) k d hd

variable {ε : ℝ}

/-- The seeds read the input `G` only at `G ((i+2-d)/2) d`, under the conditions of `heatSeed`. -/
theorem seedZ_congr (K : Construction N ε) (H : HaarChart N) (q : ℕ) {G G' : ℕ → (l : ℕ) → Form N l} {i d : ℕ}
    (h : 2 ≤ d → d ≤ i + 2 → (i + 2 - d) % 2 = 0 → (i + 2 - d) / 2 ≤ q →
      G ((i + 2 - d) / 2) d = G' ((i + 2 - d) / 2) d) :
    seedZ K H q G i d = seedZ K H q G' i d := by
  funext s
  unfold seedZ heatSeed
  by_cases hc : 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0 ∧ (i + 2 - d) / 2 ≤ q
  · simp only [if_pos hc, h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2]
  · simp only [if_neg hc]

/-- The seed is the seed of the input `0` plus the term of the input form. -/
theorem seedZ_split (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) (i d : ℕ)
    (s : Fin d → MSlot (FineZ K.b) (Link ℤ) N) :
    seedZ K H q G i d s = seedZ K H q (fun _ _ => 0) i d s +
      (if 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0 ∧ (i + 2 - d) / 2 ≤ q then
        (d.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ) ((G ((i + 2 - d) / 2) d).fineCoordZ K.b) s else 0) := by
  unfold seedZ heatSeed
  by_cases hc : 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0 ∧ (i + 2 - d) / 2 ≤ q
  · have h0 : fineSlots (Co := Link ℤ) (((0 : Form N d)).fineCoordZ K.b) s = 0 := by
      unfold fineSlots Form.fineCoordZ
      split_ifs <;> rfl
    simp only [if_pos hc, h0, mul_zero, add_zero]
  · simp only [if_neg hc, add_zero]

end YMFlow.M2.Proofs.GraphsChange
