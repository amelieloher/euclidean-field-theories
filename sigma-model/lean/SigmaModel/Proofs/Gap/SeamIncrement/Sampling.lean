module

public import SigmaModel.Defs.Cal.Sampling

/-! # Pointwise local sampling and piece normalisers, P2:L5821–5823. -/

public section

namespace SigmaModel.GapSeamIncrement

open Cal Compact

variable {K R R' n : ℕ}
variable {z : Vertices R K n} {z' : Vertices R' K n}

/-- The two endpoint uniforms and spins determine a side with given length. -/
theorem sideBoundary_match {y : Site (R/K) (R/K)} {y' : Site (R'/K) (R'/K)}
    {i : Fin 2} (hL : sideLen (K := K) y i = sideLen (K := K) y' i)
    (h₀ : z y = z' y') (h₁ : z (y + step _ _ i) = z' (y' + step _ _ i)) :
    sideBoundary z y i ≍ sideBoundary z' y' i := by
  unfold sideBoundary
  generalize sideLen (K := K) y i = a at *
  generalize sideLen (K := K) y' i = b at *
  subst b
  apply heq_of_eq
  funext x
  simp [corner, h₀, h₁]

theorem sideRead_match (S : Samplers n) {y : Site (R/K) (R/K)} {y' : Site (R'/K) (R'/K)}
    {i : Fin 2} (hL : sideLen (K := K) y i = sideLen (K := K) y' i)
    (h₀ : z y = z' y') (h₁ : z (y + step _ _ i) = z' (y' + step _ _ i)) (t : ℕ) :
    sideRead S z y i t = sideRead S z' y' i t := by
  have hb := sideBoundary_match hL h₀ h₁
  unfold sideRead sideOutput
  generalize sideBoundary z y i = v at *
  generalize sideBoundary z' y' i = v' at *
  generalize sideLen (K := K) y i = a at *
  generalize sideLen (K := K) y' i = b at *
  subst b
  obtain rfl := eq_of_heq hb
  simp [corner, h₀]

theorem sideZ_match {y : Site (R/K) (R/K)} {y' : Site (R'/K) (R'/K)} {i : Fin 2}
    (a₂ : ℝ) (cut : PassProfile 1 2)
    (hL : sideLen (K := K) y i = sideLen (K := K) y' i)
    (h₀ : z y = z' y') (h₁ : z (y + step _ _ i) = z' (y' + step _ _ i)) :
    pieceZ K a₂ cut (sideBoundary z y i) = pieceZ K a₂ cut (sideBoundary z' y' i) := by
  have hb := sideBoundary_match hL h₀ h₁
  generalize sideBoundary z y i = v at *
  generalize sideBoundary z' y' i = v' at *
  generalize sideLen (K := K) y i = a at *
  generalize sideLen (K := K) y' i = b at *
  subst b
  rw [eq_of_heq hb]

/-- Matching the four vertices and four side lengths identifies the face sampler inputs. -/
structure CellAgreement (z : Vertices R K n) (z' : Vertices R' K n)
    (y : Site (R/K) (R/K)) (y' : Site (R'/K) (R'/K)) : Prop where
  lengths : ∀ i, sideLen (K := K) y i = sideLen (K := K) y' i
  top : sideLen (K := K) (y + step _ _ 1) 0 = sideLen (K := K) (y' + step _ _ 1) 0
  right : sideLen (K := K) (y + step _ _ 0) 1 = sideLen (K := K) (y' + step _ _ 0) 1
  lowerLeft : z y = z' y'
  lowerRight : z (y + step _ _ 0) = z' (y' + step _ _ 0)
  upperLeft : z (y + step _ _ 1) = z' (y' + step _ _ 1)
  upperRight : z (y + step _ _ 0 + step _ _ 1) = z' (y' + step _ _ 0 + step _ _ 1)

variable {y : Site (R/K) (R/K)} {y' : Site (R'/K) (R'/K)}

theorem CellAgreement.boundary (S : Samplers n) (h : CellAgreement z z' y y') :
    faceBoundary S z y ≍ faceBoundary S z' y' := by
  have h₀ := h.lengths 0
  have h₁ := h.lengths 1
  have hb := sideRead_match S h₀ h.lowerLeft h.lowerRight
  have hl := sideRead_match S h₁ h.lowerLeft h.upperLeft
  have ht := sideRead_match S h.top h.upperLeft
    (by simpa only [add_right_comm] using h.upperRight)
  have hr := sideRead_match S h.right h.lowerRight h.upperRight
  unfold faceBoundary
  clear h
  generalize sideLen (K := K) y 0 = a at *
  generalize sideLen (K := K) y 1 = b at *
  generalize sideLen (K := K) y' 0 = a' at *
  generalize sideLen (K := K) y' 1 = b' at *
  subst a'; subst b'
  apply heq_of_eq
  funext x
  simp only [hb, hl, ht, hr]

theorem CellAgreement.output (S : Samplers n) (h : CellAgreement z z' y y') (p q : ℕ) :
    boxRead (faceOutput S z y) p q (corner z y) =
      boxRead (faceOutput S z' y') p q (corner z' y') := by
  have h₀ := h.lengths 0
  have h₁ := h.lengths 1
  have hb := h.boundary S
  have hv := h.lowerLeft
  unfold faceOutput
  clear h
  generalize faceBoundary S z y = v at *
  generalize faceBoundary S z' y' = v' at *
  generalize sideLen (K := K) y 0 = a at *
  generalize sideLen (K := K) y 1 = b at *
  generalize sideLen (K := K) y' 0 = a' at *
  generalize sideLen (K := K) y' 1 = b' at *
  subst a'; subst b'
  rw [eq_of_heq hb]
  simp [corner, hv]

theorem CellAgreement.faceZ (S : Samplers n) (a₂ : ℝ) (cut : PassProfile 1 2)
    (h : CellAgreement z z' y y') :
    pieceZ K a₂ cut (faceBoundary S z y) = pieceZ K a₂ cut (faceBoundary S z' y') := by
  have h₀ := h.lengths 0
  have h₁ := h.lengths 1
  have hb := h.boundary S
  clear h
  generalize faceBoundary S z y = v at *
  generalize faceBoundary S z' y' = v' at *
  generalize sideLen (K := K) y 0 = a at *
  generalize sideLen (K := K) y 1 = b at *
  generalize sideLen (K := K) y' 0 = a' at *
  generalize sideLen (K := K) y' 1 = b' at *
  subst a'; subst b'
  rw [eq_of_heq hb]

/-- Those faces whose samples can read the updated vertex. -/
@[expose] def roots {w : ℕ} (x : Site w w) : Finset (Site w w) :=
  {x, x - step w w 0, x - step w w 1, x - step w w 0 - step w w 1}

theorem CellAgreement.sideZ (a₂ : ℝ) (cut : PassProfile 1 2)
    (h : CellAgreement z z' y y') (i : Fin 2) :
    pieceZ K a₂ cut (sideBoundary z y i) = pieceZ K a₂ cut (sideBoundary z' y' i) := by
  fin_cases i
  · exact sideZ_match a₂ cut (h.lengths 0) h.lowerLeft h.lowerRight
  · exact sideZ_match a₂ cut (h.lengths 1) h.lowerLeft h.upperLeft

/-- The normalisers indexed by the lower left corner of a cell. -/
noncomputable def pieceLogs (S : Samplers n) (a₂ : ℝ) (cut : PassProfile 1 2)
    (z : Vertices R K n) (y : Site (R/K) (R/K)) : ℝ :=
  (∑ i : Fin 2, Real.log (pieceZ K a₂ cut (sideBoundary z y i))) +
    Real.log (pieceZ K a₂ cut (faceBoundary S z y))

theorem CellAgreement.pieceLogs (S : Samplers n) (a₂ : ℝ) (cut : PassProfile 1 2)
    (h : CellAgreement z z' y y') : pieceLogs S a₂ cut z y = pieceLogs S a₂ cut z' y' := by
  unfold GapSeamIncrement.pieceLogs
  rw [h.faceZ S a₂ cut]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg Real.log (h.sideZ a₂ cut i))

theorem update_agreement {x : Site (R/K) (R/K)} {u : Vertex n} (hy : y ∉ roots x) :
    CellAgreement z (Function.update z x u) y y := by
  have h₀ : y ≠ x := fun e => hy (by simp [roots, e])
  have h₁ : y + step _ _ 0 ≠ x := fun e => hy (by
    have he : y = x - step _ _ 0 := eq_sub_of_add_eq e
    simp [roots, he])
  have h₂ : y + step _ _ 1 ≠ x := fun e => hy (by
    have he : y = x - step _ _ 1 := eq_sub_of_add_eq e
    simp [roots, he])
  have h₃ : y + step _ _ 0 + step _ _ 1 ≠ x := fun e => hy (by
    have he : y = x - step _ _ 1 - step _ _ 0 := eq_sub_of_add_eq (eq_sub_of_add_eq e)
    rw [sub_right_comm] at he
    simp [roots, he])
  exact ⟨fun _ => rfl, rfl, rfl, by simp [h₀], by simp [h₁], by simp [h₂], by simp [h₃]⟩

theorem log_increment_eq [NeZero (R/K)] [NeZero (R'/K)]
    (S : Samplers n) (a₂ : ℝ) (cut : PassProfile 1 2)
    (x : Site (R/K) (R/K)) (x' : Site (R'/K) (R'/K)) (u : Vertex n)
    (f : Site (R/K) (R/K) → Site (R'/K) (R'/K)) (hf : Function.Injective f)
    (hf' : (roots x).image f = roots x')
    (h : ∀ y ∈ roots x, CellAgreement z z' y (f y))
    (h' : ∀ y ∈ roots x,
      CellAgreement (Function.update z x u) (Function.update z' x' u) y (f y)) :
    (∑ y, (pieceLogs S a₂ cut (Function.update z x u) y - pieceLogs S a₂ cut z y)) =
      ∑ y, (pieceLogs S a₂ cut (Function.update z' x' u) y - pieceLogs S a₂ cut z' y) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (roots x)),
    ← Finset.sum_subset (Finset.subset_univ (roots x')), ← hf',
    Finset.sum_image (fun _ _ _ _ he => hf he)]
  · exact Finset.sum_congr rfl fun y hy => by
      rw [(h y hy).pieceLogs S a₂ cut, (h' y hy).pieceLogs S a₂ cut]
  · intro y _ hy
    rw [(update_agreement (z := z') (u := u) hy).pieceLogs S a₂ cut, sub_self]
  · intro y _ hy
    rw [(update_agreement (z := z) (u := u) hy).pieceLogs S a₂ cut, sub_self]

theorem energy_update [NeZero (R/K)] (S : Samplers n) (a₂ : ℝ) (cut : PassProfile 1 2)
    (W : Config (Site R R) n → ℝ) (x : Site (R/K) (R/K)) (u : Vertex n) :
    energy S W a₂ cut (Function.update z x u) - energy S W a₂ cut z =
      W (Cal.output S (Function.update z x u)) - W (Cal.output S z) -
        ∑ y, (pieceLogs S a₂ cut (Function.update z x u) y - pieceLogs S a₂ cut z y) := by
  unfold energy pieceLogs
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end SigmaModel.GapSeamIncrement
