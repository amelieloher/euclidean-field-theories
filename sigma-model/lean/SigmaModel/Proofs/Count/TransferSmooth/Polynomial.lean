module

public import SigmaModel.Proofs.Count.TransferSmooth.BasisJets
public import SigmaModel.Proofs.Count.TransferSmooth.Graph

/-! # Retained polynomial coefficient differences (L7017–L7021, L7071). -/

public section

namespace SigmaModel.CountTransfer

open Classical LocSiteSums

theorem restoration_graph_eq_of_sym {n : ℕ} (R S : Restoration ℂ n) (hs : R.sym = S.sym)
    (Y : Lattice) {k : ℕ} (d : Fin k → Site 0 0 × Site 0 0) :
    R.graph Y d = S.graph Y d := by
  unfold Restoration.graph
  rw [hs]

theorem graph_displacement_norm {n : ℕ} (R : Restoration ℂ n)
    (hs : (false, false, false) ∈ R.sym) (Y : Lattice) {k D : ℕ}
    (d : Fin k → Site 0 0 × Site 0 0) (E : Finset (EdgeOf Lattice))
    (he : R.graph Y d = E)
    (hd : ∀ x ∈ Periods.plane.sites E, stepNorm (x - Y) ≤ D) :
    ∀ i, stepNorm (toLattice (d i).1) ≤ D ∧ stepNorm (toLattice (d i).2) ≤ D := by
  intro i
  have h := (restoration_graph_reads R Y d).2.2 _ hs i
  rw [he] at h
  have h₁ := hd _ h.1
  have h₂ := hd _ h.2
  simpa [sqMap, add_sub_cancel_left] using And.intro h₁ h₂

private theorem polyRaw_finite {n : ℕ} (R : Restoration ℂ n)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (p : ℕ × ℕ) (S : Finset (Fin p.2 → Site 0 0 × Site 0 0))
    (hS : ∀ d, R.graph Y d = E → d ∈ S) (q : Config Lattice n) :
    ((∑' d : Fin p.2 → Site 0 0 × Site 0 0,
      if Periods.plane.sites E = P ∧ R.graph Y d = E then
        R.poly p.1 p.2 d * polyTermOn R.sym d (toPlane Y) (Periods.plane.extend q)
        else 0 : ℝ) : ℂ) =
    ∑ d ∈ S, if Periods.plane.sites E = P ∧ R.graph Y d = E then
      (R.poly p.1 p.2 d : ℂ) * (polyTermOn R.sym d (toPlane Y) (Periods.plane.extend q) : ℂ)
      else 0 := by
  rw [tsum_eq_sum (s := S)]
  · push_cast
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  · intro d hd
    split_ifs with h
    · exact (hd (hS d h.2)).elim
    · rfl

/-- Uniform entrywise continuity of the grouped polynomial family at bounded support size and
displacement. The common strength is held fixed in this estimate. -/
theorem polyRaw_data_jet (n r : ℕ) (sym : Finset (Bool × Bool × Bool))
    (u : ℝ) (hu : 0 < u) (D N : ℕ) (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R S : Restoration ℂ n),
      R.sym = sym → S.sym = sym → (false, false, false) ∈ sym →
      ∀ (B : ℂ) (t : ℝ), 0 ≤ t →
      (∀ p ∈ polyOrders, ‖B ^ ((p.2 : ℤ) - p.1)‖ ≤ B₀) →
      (∀ p ∈ polyOrders, ∀ d, |R.poly p.1 p.2 d - S.poly p.1 p.2 d| ≤ t) →
      ∀ (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)),
      (Periods.plane.sites E).card ≤ N →
      (∀ x ∈ Periods.plane.sites E, stepNorm (x - Y) ≤ D) →
      Periods.plane.JetLe r u Y E
        ((R.polyRaw B - S.polyRaw B) Y P E) (C * t) := by
  choose K hK hj using fun k => polyTerm_jet n k r sym u hu D
  let Q (p : ℕ × ℕ) := B₀ * ((N : ℝ)^2) ^ p.2 * K p.2
  refine ⟨∑ p ∈ polyOrders, Q p, Finset.sum_nonneg (fun p _ =>
    mul_nonneg (mul_nonneg hB₀ (by positivity)) (hK p.2).le), ?_⟩
  intro R S hR hS hid B t ht hB hd Y P E hN hD
  have hsym : R.sym = S.sym := hR.trans hS.symm
  choose F hF hFC using fun p : ℕ × ℕ =>
    finite_graph_displacements R (hR.symm ▸ hid) Y E p.2
  have hg (p : ℕ × ℕ) (d : Fin p.2 → Site 0 0 × Site 0 0) :
      S.graph Y d = E → d ∈ F p := fun he =>
      hF p d ((restoration_graph_eq_of_sym R S hsym Y d).trans he)
  let f (p : ℕ × ℕ) (d : Fin p.2 → Site 0 0 × Site 0 0) (q : Config Lattice n) : ℂ :=
    if Periods.plane.sites E = P ∧ R.graph Y d = E then
      ((R.poly p.1 p.2 d - S.poly p.1 p.2 d : ℝ) : ℂ) *
        (polyTermOn sym d (toPlane Y) (Periods.plane.extend q) : ℂ)
    else 0
  have he : (R.polyRaw B - S.polyRaw B) Y P E = fun q =>
      ∑ p ∈ polyOrders, B ^ ((p.2 : ℤ) - p.1) * ∑ d ∈ F p, f p d q := by
    funext q
    simp only [Pi.sub_apply, Restoration.polyRaw]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    let g (R' : Restoration ℂ n) :=
      ((∑' d : Fin p.2 → Site 0 0 × Site 0 0,
        if Periods.plane.sites E = P ∧ R'.graph Y d = E then
          R'.poly p.1 p.2 d * polyTermOn R'.sym d (toPlane Y) (Periods.plane.extend q)
          else 0 : ℝ) : ℂ)
    change B ^ ((p.2 : ℤ) - p.1) * g R - B ^ ((p.2 : ℤ) - p.1) * g S = _
    dsimp only [g]
    rw [polyRaw_finite R Y P E p (F p) (hF p) q, polyRaw_finite S Y P E p (F p) (hg p) q]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    unfold f
    rw [← restoration_graph_eq_of_sym R S hsym Y d, hR, hS]
    split_ifs <;> push_cast <;> ring
  have hf_smooth (p : ℕ × ℕ) (d : Fin p.2 → Site 0 0 × Site 0 0)
      (q : Config Lattice n) (m : ℕ) (A : Fin m → Lattice → Skew n) :
      ContDiffAt ℝ r (fun z => f p d (rotateSpins A z q)) 0 := by
    unfold f
    split_ifs
    · exact contDiffAt_const.mul (polyTerm_rotation_smooth sym Y d A q)
    · exact contDiffAt_const
  have hf_jet (p : ℕ × ℕ) (hp : p ∈ polyOrders) (d : Fin p.2 → Site 0 0 × Site 0 0) :
      Periods.plane.JetLe r u Y E (f p d) (t * K p.2) := by
    unfold f
    by_cases h : Periods.plane.sites E = P ∧ R.graph Y d = E
    · simp only [ite_eq_left h]
      have hj' := hj p.2 Y d E (graph_displacement_norm R (hR.symm ▸ hid) Y d E h.2 hD)
      apply Tools.jetLe_mono (Tools.jetLe_const_mul _ hj'
        (fun q _ m A => polyTerm_rotation_smooth sym Y d A q))
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hd p hp d) (hK p.2).le
    · simp only [ite_eq_right h]
      exact Tools.jetLe_mono Tools.jetLe_zero (mul_nonneg ht (hK p.2).le)
  have hterm (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      Periods.plane.JetLe r u Y E
        (fun q => B ^ ((p.2 : ℤ) - p.1) * ∑ d ∈ F p, f p d q) (Q p * t) := by
    have hj' := Tools.jetLe_sum (F p) (fun d _ => hf_jet p hp d)
      (fun d _ q _ m A => hf_smooth p d q m A)
    apply Tools.jetLe_mono (Tools.jetLe_const_mul _ hj'
      (fun q _ m A => ContDiffAt.sum fun d _ => hf_smooth p d q m A))
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((F p).card : ℝ) ≤ ((N : ℝ)^2) ^ p.2 := by
      exact_mod_cast (hFC p).trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hN _) _)
    dsimp [Q]
    calc
      _ ≤ B₀ * (((N : ℝ)^2) ^ p.2 * (t * K p.2)) := by
        exact mul_le_mul (hB p hp) (mul_le_mul_of_nonneg_right hcard
          (mul_nonneg ht (hK p.2).le))
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ht (hK p.2).le)) hB₀
      _ = _ := by ring
  rw [he]
  have h := Tools.jetLe_sum polyOrders hterm (fun p _ q _ m A =>
    contDiffAt_const.mul (ContDiffAt.sum fun d _ => hf_smooth p d q m A))
  rw [← Finset.sum_mul] at h
  exact h

end SigmaModel.CountTransfer


