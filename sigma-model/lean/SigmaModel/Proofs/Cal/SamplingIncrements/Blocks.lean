module

public import SigmaModel.Statements.Cal.Sampling
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# The piece normalisers of the energy, for CalSamplingIncrements

P2:L4569, L4606, "at large separation local terms cancel": the logarithms of the side and face
normalisers attached to a vertex `y` read the vertex variables on the square
`{y, y+e₁, y+e₂, y+e₁+e₂}` only.
-/

public section

namespace SigmaModel.CalSamplingIncrements

open Cal

section Sum

variable {m : ℕ} {β : Type*}

private def square (y : Site m m) : Finset (Site m m) :=
  {y, y + step m m 0, y + step m m 1, y + step m m 0 + step m m 1}

variable [NeZero m] (f : (Site m m → β) → Site m m → ℝ)

/-- One change of a sum of terms which read the squares only. -/
private theorem square_single
    (hf : ∀ ω ω' y, (∀ p ∈ square y, ω p = ω' p) → f ω y = f ω' y)
    {M : ℝ} (hM : ∀ ω y, |f ω y| ≤ M) (ω : Site m m → β) (z : Site m m) (u : β) :
    |∑ y, f (Function.update ω z u) y - ∑ y, f ω y| ≤ 8 * M := by
  set S : Finset (Site m m) :=
    {z, z - step m m 0, z - step m m 1, z - step m m 0 - step m m 1} with hS
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ω z)
  have hout (y : Site m m) (hy : y ∉ S) : f (Function.update ω z u) y - f ω y = 0 := by
    refine sub_eq_zero.mpr (hf _ _ y fun p hp => Function.update_of_ne ?_ _ _)
    rintro rfl
    apply hy
    simp only [square, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [hS, Finset.mem_insert, Finset.mem_singleton]
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (Or.inl (by abel)))
    · exact Or.inr (Or.inr (Or.inr (by abel)))
  have hcard : S.card ≤ 4 := Finset.card_le_four
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ S) fun y _ hy => hout y hy]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 * M) fun y _ =>
    (abs_sub _ _).trans ((add_le_add (hM _ _) (hM _ _)).trans_eq (by ring))).trans ?_
  rw [nsmul_eq_mul]
  have h : (S.card : ℝ) ≤ 4 := by exact_mod_cast hcard
  nlinarith

/-- The mixed difference of such a sum vanishes for vertices not within one square. -/
private theorem square_mixed
    (hf : ∀ ω ω' y, (∀ p ∈ square y, ω p = ω' p) → f ω y = f ω' y)
    (ω : Site m m → β) {z w : Site m m} (hzw : 4 < siteDist z w) (u v : β) :
    ∑ y, f (Function.update (Function.update ω z u) w v) y -
      ∑ y, f (Function.update ω w v) y - ∑ y, f (Function.update ω z u) y +
      ∑ y, f ω y = 0 := by
  have hne : z ≠ w := by
    rintro rfl
    rw [(Bg.PathGeometry.dist_zero_iff z z).mpr rfl] at hzw
    omega
  have near (y : Site m m) (p : Site m m) (hp : p ∈ square y) : siteDist y p ≤ 2 := by
    have h₀ := Bg.PathGeometry.dist_step_le (t := m) (w := m) (y, 0)
    have h₁ := Bg.PathGeometry.dist_step_le (t := m) (w := m) (y, 1)
    have h₂ := Bg.PathGeometry.dist_step_le (t := m) (w := m) (y + step m m 0, 1)
    simp only [square, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [(Bg.PathGeometry.dist_zero_iff p p).mpr rfl]
      omega
    · exact h₀.trans (by omega)
    · exact h₁.trans (by omega)
    · exact (Bg.PathGeometry.dist_triangle y (y + step m m 0) _).trans (by
        dsimp only at h₀ h₂
        omega)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hz : z ∈ square y
  · have hw : w ∉ square y := by
      intro hw
      have a := near y z hz
      have b := near y w hw
      have t := Bg.PathGeometry.dist_triangle z y w
      rw [Bg.PathGeometry.dist_comm z y] at t
      omega
    have e (ω : Site m m → β) : f (Function.update ω w v) y = f ω y :=
      hf _ _ y fun p hp => Function.update_of_ne (fun h : p = w => hw (h ▸ hp)) _ _
    rw [e, e]
    ring
  · have e (ω : Site m m → β) : f (Function.update ω z u) y = f ω y :=
      hf _ _ y fun p hp => Function.update_of_ne (fun h : p = z => hz (h ▸ hp)) _ _
    rw [Function.update_comm hne, e, e]
    ring

end Sum

variable {R K n : ℕ} (S : Samplers n) (a₂ : ℝ) (cut : Compact.PassProfile 1 2)

/-- The logarithms of the normalisers of the two sides and of the face at `y`. -/
noncomputable def logPieces (ω : Vertices R K n) (y : Site (R/K) (R/K)) : ℝ :=
  (∑ i : Fin 2, Real.log (pieceZ K a₂ cut (sideBoundary ω y i))) +
    Real.log (pieceZ K a₂ cut (faceBoundary S ω y))

theorem abs_logPieces_le {B : ℝ} (ω : Vertices R K n) (y : Site (R/K) (R/K))
    (hside : ∀ i, |Real.log (pieceZ K a₂ cut (sideBoundary ω y i))| ≤ B)
    (hface : |Real.log (pieceZ K a₂ cut (faceBoundary S ω y))| ≤ B) :
    |logPieces S a₂ cut ω y| ≤ 3 * B := by
  unfold logPieces
  rw [Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (hside 0) (hside 1))) hface).trans_eq ?_)
  ring

theorem energy_eq_logPieces [NeZero (R/K)] (W : Config (Site R R) n → ℝ)
    (ω : Vertices R K n) :
    energy S W a₂ cut ω = W (Cal.output S ω) - ∑ y, logPieces S a₂ cut ω y := by
  unfold energy logPieces
  rw [Finset.sum_add_distrib, sub_sub]

private theorem sideBoundary_congr {ω ω' : Vertices R K n} {y : Site (R/K) (R/K)} {i : Fin 2}
    (h₀ : ω y = ω' y) (h₁ : ω (y + step (R/K) (R/K) i) = ω' (y + step (R/K) (R/K) i)) :
    sideBoundary ω y i = sideBoundary ω' y i := by
  funext z
  simp only [sideBoundary, corner, h₀, h₁]

private theorem sideRead_congr {ω ω' : Vertices R K n} {y : Site (R/K) (R/K)} {i : Fin 2}
    (h₀ : ω y = ω' y) (h₁ : ω (y + step (R/K) (R/K) i) = ω' (y + step (R/K) (R/K) i))
    (x : ℕ) : sideRead S ω y i x = sideRead S ω' y i x := by
  unfold sideRead sideOutput corner
  rw [sideBoundary_congr h₀ h₁, h₀]

private theorem logPieces_congr (ω ω' : Vertices R K n) (y : Site (R/K) (R/K))
    (h : ∀ p ∈ square y, ω p = ω' p) : logPieces S a₂ cut ω y = logPieces S a₂ cut ω' y := by
  have h₀ := h y (by simp [square])
  have h₁ := h (y + step (R/K) (R/K) 0) (by simp [square])
  have h₂ := h (y + step (R/K) (R/K) 1) (by simp [square])
  have h₃ := h (y + step (R/K) (R/K) 0 + step (R/K) (R/K) 1) (by simp [square])
  have side (i : Fin 2) : sideBoundary ω y i = sideBoundary ω' y i := by
    refine sideBoundary_congr h₀ ?_
    fin_cases i
    · exact h₁
    · exact h₂
  have face : faceBoundary S ω y = faceBoundary S ω' y := by
    have r₀ := sideRead_congr S (i := 0) h₀ h₁
    have r₁ := sideRead_congr S (i := 1) h₀ h₂
    have r₂ := sideRead_congr S (ω := ω) (ω' := ω') (y := y + step (R/K) (R/K) 1) (i := 0) h₂
      (by rw [add_right_comm]; exact h₃)
    have r₃ := sideRead_congr S (ω := ω) (ω' := ω') (y := y + step (R/K) (R/K) 0) (i := 1) h₁ h₃
    funext z
    unfold faceBoundary
    rw [r₀, r₁, r₂, r₃]
  unfold logPieces
  rw [face]
  simp only [side]

variable [NeZero (R/K)]

/-- One vertex changes the sum of the logarithms of the normalisers by a bounded amount. -/
theorem logPieces_single {B : ℝ} (hB : ∀ (ω : Vertices R K n) y, |logPieces S a₂ cut ω y| ≤ B)
    (ω : Vertices R K n) (z : Site (R/K) (R/K)) (u : Vertex n) :
    |∑ y, logPieces S a₂ cut (Function.update ω z u) y - ∑ y, logPieces S a₂ cut ω y| ≤
      8 * B :=
  square_single (logPieces S a₂ cut) (logPieces_congr S a₂ cut) hB ω z u

theorem logPieces_mixed (ω : Vertices R K n) {z w : Site (R/K) (R/K)} (hzw : 4 < siteDist z w)
    (u v : Vertex n) :
    ∑ y, logPieces S a₂ cut (Function.update (Function.update ω z u) w v) y -
      ∑ y, logPieces S a₂ cut (Function.update ω w v) y -
      ∑ y, logPieces S a₂ cut (Function.update ω z u) y +
      ∑ y, logPieces S a₂ cut ω y = 0 :=
  square_mixed (logPieces S a₂ cut) (logPieces_congr S a₂ cut) ω hzw u v

end SigmaModel.CalSamplingIncrements
