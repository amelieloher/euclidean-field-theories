module

public import YMFlow.M2.Statements.Heat

/-!
# GraphsBound: part (i), "it depends only on `K` and on the forms of weight at most `j`" (`PartDep`)

`heatU Γ Y j` reads the seeds `Y i` with `1 ≤ i ≤ j` only (`heatQuad` reads the weights `i` and `j - i`,
`1 ≤ i < j`), and the seed of weight `i` reads the input form `G_{h,d}`, `d + 2h - 2 = i`, only for `h ≤ q`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.GraphsBound

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type}

theorem heatQuad_congr (Γ : Fi → Fi → ℝ) (j : ℕ) {prev prev' : (i : ℕ) → i < j → ℕ → (d : ℕ) → MKern Fi Co N d}
    (h : ∀ i (hi : i < j), 1 ≤ i → prev i hi = prev' i hi) (k d : ℕ) :
    heatQuad Γ j prev k d = heatQuad Γ j prev' k d := by
  funext s
  unfold heatQuad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hi
  · rw [h i i.isLt hi, h (j - i) (by omega) (by omega)]
  · rfl

theorem heatStep_congr (Γ : Fi → Fi → ℝ) {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d} (j : ℕ)
    {prev prev' : (i : ℕ) → i < j → ℕ → (d : ℕ) → MKern Fi Co N d} (hY : Y j = Y' j)
    (h : ∀ i (hi : i < j), 1 ≤ i → prev i hi = prev' i hi) :
    ∀ k, heatStep Γ Y j prev k = heatStep Γ Y' j prev' k
  | 0 => by simp only [heatStep, hY]
  | k + 1 => by
    funext d s
    simp only [heatStep]
    rw [heatStep_congr Γ j hY h k, heatQuad_congr Γ j h k d]

/-- `heatU` at the weight `j ≥ 1` reads the seeds of the weights `1, …, j` only. -/
theorem heatU_congr (Γ : Fi → Fi → ℝ) {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d} :
    ∀ j, 1 ≤ j → (∀ i, 1 ≤ i → i ≤ j → Y i = Y' i) → heatU Γ Y j = heatU Γ Y' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hY
    rw [heatU, heatU]
    funext k
    exact heatStep_congr Γ j (hY j hj le_rfl)
      (fun i hi hi1 => ih i hi hi1 fun i' h1 h2 => hY i' h1 (by omega)) k

theorem heatOut_congr [DecidableEq Co] {Γ : Fi → Fi → ℝ} (J : Fi → Co → ℝ) {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d}
    {j : ℕ} (h : heatU Γ Y j = heatU Γ Y' j) (d : ℕ) : heatOut Γ J Y j d = heatOut Γ J Y' j d := by
  unfold heatOut
  rw [h]

theorem fineSlots_zero (b : ℕ) {d : ℕ} (s : Fin d → MSlot (FineZ b) (Link ℤ) N) :
    fineSlots (Co := Link ℤ) ((0 : Form N d).fineCoordZ b) s = 0 := by
  unfold fineSlots
  split_ifs
  · rfl
  · rfl

/-- The part of the input forms of a seed, with the cut-off `h ≤ q` moved into the form. -/
theorem seedTerm_eq (b q : ℕ) (G : ℕ → (l : ℕ) → Form N l) (i d : ℕ) (s : Fin d → MSlot (FineZ b) (Link ℤ) N) :
    (if 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0 ∧ (i + 2 - d) / 2 ≤ q then
      (d.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ) ((G ((i + 2 - d) / 2) d).fineCoordZ b) s else 0) =
    if 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0 then
      (d.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ)
        ((if (i + 2 - d) / 2 ≤ q then G ((i + 2 - d) / 2) d else 0).fineCoordZ b) s else 0 := by
  by_cases h1 : 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0
  · by_cases h2 : (i + 2 - d) / 2 ≤ q
    · rw [if_pos ⟨h1.1, h1.2.1, h1.2.2, h2⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.2.2.2), if_pos h1, if_neg h2, fineSlots_zero, mul_zero]
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩), if_neg h1]

theorem seedZ_congr {ε : ℝ} (K : Construction N ε) (H : HaarChart N) {q q' : ℕ} {G G' : ℕ → (l : ℕ) → Form N l}
    {j : ℕ} (hG : ∀ h' l', 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 → l' + 2 * h' - 2 ≤ j →
      (if h' ≤ q then G h' l' else 0) = (if h' ≤ q' then G' h' l' else 0))
    (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : seedZ K H q G i = seedZ K H q' G' i := by
  funext d s
  simp only [seedZ, heatSeed]
  rw [seedTerm_eq, seedTerm_eq]
  congr 1
  by_cases hc : 2 ≤ d ∧ d ≤ i + 2 ∧ (i + 2 - d) % 2 = 0
  · rw [if_pos hc, if_pos hc, hG _ d hc.1 (by omega) (by omega)]
  · rw [if_neg hc, if_neg hc]

/-- **Part (i)**: the outputs of weight `j` depend only on the forms of weight at most `j`. -/
theorem partDep {ε : ℝ} (K : Construction N ε) : GraphsBound.PartDep K := by
  intro H Kq q q' G G' j hj hG
  have hU : heatU (gammaZ K Kq) (seedZ K H q G) j = heatU (gammaZ K Kq) (seedZ K H q' G') j :=
    heatU_congr _ j hj fun i hi hij => seedZ_congr K H hG i hi hij
  refine ⟨fun h l _ hw => ?_, ?_⟩
  · simp only [GprimeZ, hw, heatOut_congr (jZ K Kq) hU]
  · funext B
    simp only [PZ, heatP, heatOut_congr (jZ K Kq) hU]
