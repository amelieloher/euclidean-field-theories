module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Sec09a.Room.Geometry

/-!
# Displacements on the three cut intervals

Apply the displacement bound after the cap at the middle run and the two
shifted runs used in Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem run_shift (N j δ : ℕ) {f : ℕ → ℝ}
    (hj : j + δ = (N + 2) / 3) (_hN : 64 ≤ N) :
    levelRunAverage N f =
      runAverage j (N / 2 + 1 - ((N + 2) / 3)) (fun k => f (k + δ)) := by
  let n := N / 2 + 1 - ((N + 2) / 3)
  let e : ℕ ↪ ℕ := ⟨fun k => k + δ, fun a b h => Nat.add_right_cancel h⟩
  have he : (Finset.Ico j (j + n)).map e = Finset.Ico ((N + 2) / 3) (N / 2 + 1) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_Ico]
    change (∃ i, (j ≤ i ∧ i < j + n) ∧ i + δ = k) ↔ _
    dsimp only [n]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hk
      exact ⟨k - δ, by omega, by omega⟩
  unfold levelRunAverage runAverage
  rw [levelRun_eq_Ico_room, Nat.card_Ico]
  change ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico ((N + 2) / 3) (N / 2 + 1), f k) =
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico j (j + n), f (k + δ)
  rw [← he, Finset.sum_map]
  rfl

/-- All three squared displacements are integrable at every cut, with the
required averaged bounds for the neighbour lengths and the middle length. -/
public theorem room_displacements (hdsp : LevelDisplacement.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ ε : ℝ, ε ≤ ε₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ),
      IsLevelBase η Cw ε P ξ d v N s a b ℓ →
      let t := levelSbar s ℓ
      let μ := heightSampledLaw η d v P ξ N
      let FL (k : ℕ) (p : Ω × Path) := ‖p.2 k - p.2 ((k - t : ℕ) : ℝ)‖ ^ 2
      let FM (k : ℕ) (p : Ω × Path) := ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2
      let FR (k : ℕ) (p : Ω × Path) :=
        ‖p.2 ((k + s + t : ℕ) : ℝ) - p.2 ((k + s : ℕ) : ℝ)‖ ^ 2
      (∀ k ∈ levelRun N, Integrable (FL k) μ ∧ Integrable (FM k) μ ∧ Integrable (FR k) μ) ∧
      levelRunAverage N (fun k => ∫ p, FL k p ∂μ) ≤ C * t * b ∧
      levelRunAverage N (fun k => ∫ p, FM k p ∂μ) ≤ C * s * b ∧
      levelRunAverage N (fun k => ∫ p, FR k p ∂μ) ≤ C * t * b := by
  obtain ⟨ε₀, C, hε₀, hC, hdisp⟩ := hdsp η Cw hCw
  refine ⟨ε₀, C, hε₀, hC, ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hlev t μ FL FM FR
  have hbase := hlev
  rcases hlev with ⟨hε', _, _, _, hs, _, _, hℓ, _, _, _, _, _, _, htN, _, _⟩
  have hℓ₀ := (one_div_pos.mpr hε').le.trans hℓ
  have hst : s ≤ t := (neighbour_duration hs hℓ₀).1
  have htN' : 16 * t ≤ N := by
    have hh := htN.trans (mul_le_mul_of_nonneg_right (min_le_right ε (1 / 16)) (Nat.cast_nonneg N))
    change (t : ℝ) ≤ 1 / 16 * N at hh
    exact_mod_cast (show (16 : ℝ) * t ≤ N by linarith)
  have hN : 64 ≤ N := by omega
  let j := (N + 2) / 3
  let n := N / 2 + 1 - j
  obtain ⟨hM, hL, hR⟩ := levelCut_runs hs hst htN'
  obtain ⟨hLi, hLb⟩ := hdisp Ω P ξ hξ ε hε d v N s a b ℓ hbase t (Or.inr rfl) (j - t) n hL
  obtain ⟨hMi, hMb⟩ := hdisp Ω P ξ hξ ε hε d v N s a b ℓ hbase s (Or.inl rfl) j n hM
  obtain ⟨hRi, hRb⟩ := hdisp Ω P ξ hξ ε hε d v N s a b ℓ hbase t (Or.inr rfl) (j + s) n hR
  have hj : t ≤ j := by dsimp only [j]; omega
  have hEnd : j + n = N / 2 + 1 := by dsimp only [j, n]; omega
  refine ⟨fun k hk => ?_, ?_, ?_, ?_⟩
  · have hkt := levelCut_lengths hk hs hst htN'
    rw [levelRun_eq_Ico_room, Finset.mem_Ico] at hk
    have hlk : k - t ∈ Finset.Ico (j - t) (j - t + n) := by
      rw [Finset.mem_Ico]
      change j ≤ k ∧ k < N / 2 + 1 at hk
      omega
    have hmk : k ∈ Finset.Ico j (j + n) := by
      rw [Finset.mem_Ico, hEnd]
      exact hk
    have hrk : k + s ∈ Finset.Ico (j + s) (j + s + n) := by
      rw [Finset.mem_Ico]
      change j ≤ k ∧ k < N / 2 + 1 at hk
      omega
    refine ⟨?_, hMi k hmk, hRi (k + s) hrk⟩
    have hh := hLi (k - t) hlk
    rw [hkt.2.1] at hh
    exact hh
  · rw [run_shift N (j - t) t (Nat.sub_add_cancel hj) hN]
    have he (k : ℕ) : FL (k + t) = fun p => ‖p.2 ((k + t : ℕ) : ℝ) - p.2 k‖ ^ 2 := by
      dsimp only [FL]
      rw [Nat.add_sub_cancel]
    simp_rw [he]
    exact hLb
  · rw [run_shift N j 0 (Nat.add_zero j) hN]
    simpa only [Nat.add_zero, meanSquaredDisplacement, FM, μ, n, j] using hMb
  · unfold levelRunAverage
    rw [levelRun_eq_Ico_room, Nat.card_Ico]
    change (n : ℝ)⁻¹ * (∑ k ∈ Finset.Ico j (N / 2 + 1), ∫ p, FR k p ∂μ) ≤ _
    let e : ℕ ↪ ℕ := ⟨fun k => k + s, fun k k' h => Nat.add_right_cancel h⟩
    have he : (Finset.Ico j (N / 2 + 1)).map e = Finset.Ico (j + s) (j + s + n) := by
      ext k
      simp only [Finset.mem_map, Finset.mem_Ico]
      change (∃ i, (j ≤ i ∧ i < N / 2 + 1) ∧ i + s = k) ↔ _
      constructor
      · rintro ⟨i, hi, rfl⟩
        omega
      · intro hk
        exact ⟨k - s, by omega, by omega⟩
    unfold meanSquaredDisplacement runAverage at hRb
    rw [← he, Finset.sum_map] at hRb
    exact hRb

end KPZ.Room
