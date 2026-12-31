module

public import SigmaModel.Proofs.Step.DiskSums.RawTests
public import SigmaModel.Proofs.Step.DiskSums.FiniteFamily

/-! Absolute convergence of the counterterm values on the disk (L7012–L7019, L7030). -/

public section

namespace SigmaModel

namespace DiskMajorized

variable {ι : Type} {U : Set ℂ} {f g : ι → ℂ → ℂ}

theorem add (hf : DiskMajorized U f) (hg : DiskMajorized U g) :
    DiskMajorized U (fun i z => f i z + g i z) := by
  obtain ⟨N, hN, hn⟩ := hf
  obtain ⟨M, hM, hm⟩ := hg
  exact ⟨fun i => N i + M i, hN.add hM, fun i z hz =>
    (norm_add_le _ _).trans (add_le_add (hn i z hz) (hm i z hz))⟩

theorem const_mul (hf : DiskMajorized U f) (c : ℂ) :
    DiskMajorized U (fun i z => c * f i z) := by
  obtain ⟨N, hN, hn⟩ := hf
  exact ⟨fun i => ‖c‖ * N i, hN.mul_left _, fun i z hz => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hn i z hz) (norm_nonneg _)⟩

theorem subtype (hf : DiskMajorized U f) (q : ι → Prop) :
    DiskMajorized U (fun (i : Subtype q) z => f i.val z) := by
  obtain ⟨N, hN, hn⟩ := hf
  exact ⟨fun i => N i.val, hN.subtype _, fun i z hz => hn i.val z hz⟩

theorem summable_norm (hf : DiskMajorized U f) {z : ℂ} (hz : z ∈ U) :
    Summable fun i => ‖f i z‖ := by
  obtain ⟨N, hN, hn⟩ := hf
  exact hN.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hn i z hz)

end DiskMajorized

namespace DiskSums

open Classical

variable {n : ℕ} {X : StepData} {D : ℂ → BulkPart ℂ n} {U : Set ℂ}
variable {e v : Amb n} (h : IsFrame e v)

/-- The coefficient of an individual polynomial order, before its strength prefactor. -/
noncomputable def polyPiece (R : Restoration ℂ n) (p : ℕ × ℕ)
    (Y : Lattice) (k : Key) (V : Config Lattice n) : ℂ :=
  ((∑' r : Fin p.2 → Site 0 0 × Site 0 0,
    if Periods.plane.sites k.2 = k.1 ∧ R.graph Y r = k.2 then
      R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V)
    else 0 : ℝ) : ℂ)

/-- The part of the counterterm which uses the raw value and the two affine tests. -/
noncomputable def rawCounter (Y : Lattice) (p : Key) (V : Config Lattice n) (z : ℂ) : ℂ :=
  value (X := X) (D := D) h Y p z +
    ∑ μ, (axisSquare μ Y V : ℂ) * slope (X := X) (D := D) h Y μ p z

/-- The remainder is a fixed finite family multiplied by the shift and strength powers. -/
noncomputable def modelPiece (R : Restoration ℂ n)
    (k : Option {p : ℕ × ℕ // p ∈ polyOrders}) (Y : Lattice)
    (p : Key) (V : Config Lattice n) : ℂ :=
  match k with
  | none => R.energyRaw Y p.1 p.2 V -
      ∑ μ, R.testSlope μ Y (R.energyRaw Y p.1 p.2) * (axisSquare μ Y V : ℂ)
  | some q => polyPiece R q.val Y p V

noncomputable def modelCoeff (R : Restoration ℂ n)
    (k : Option {p : ℕ × ℕ // p ∈ polyOrders}) : ℂ :=
  match k with
  | none => R.shift
  | some q => R.strength ^ ((q.val.2 : ℤ) - q.val.1)

private theorem counter_algebra (v shift energy poly : ℂ) (a d s : Fin 2 → ℂ) :
    v + (∑ μ, (a μ - shift * d μ) * s μ) + shift * energy + poly =
      v + (∑ μ, s μ * a μ) + (shift * (energy - ∑ μ, d μ * s μ) + poly) := by
  simp only [Fin.sum_univ_two]
  ring

theorem counter_parts (R : Restoration ℂ n) (Y : Lattice) (p : Key)
    (V : Config Lattice n) :
    R.counter Y p.1 p.2 V = R.testValue (R.raw Y p.1 p.2) +
      (∑ μ, (axisSquare μ Y V : ℂ) * R.testSlope μ Y (R.raw Y p.1 p.2)) +
      (R.shift * (R.energyRaw Y p.1 p.2 V -
        ∑ μ, R.testSlope μ Y (R.energyRaw Y p.1 p.2) * (axisSquare μ Y V : ℂ)) +
        R.polyRaw R.strength Y p.1 p.2 V) := by
  unfold Restoration.counter Restoration.slopeRest
  exact counter_algebra _ _ _ _ _ _ _

/-- The affine extraction reads the new raw family with the fixed model data. -/
theorem counter_update_parts (R : Restoration ℂ n) (F : TermFamily ℂ n Lattice)
    (Y : Lattice) (p : Key) (V : Config Lattice n) :
    let S := {R with raw := F}
    S.counter Y p.1 p.2 V = S.testValue (S.raw Y p.1 p.2) +
      (∑ μ, (axisSquare μ Y V : ℂ) * S.testSlope μ Y (S.raw Y p.1 p.2)) +
      (S.shift * (R.energyRaw Y p.1 p.2 V -
        ∑ μ, R.testSlope μ Y (R.energyRaw Y p.1 p.2) * (axisSquare μ Y V : ℂ)) +
        R.polyRaw S.strength Y p.1 p.2 V) := by
  cases R
  exact counter_parts _ Y p V

private theorem polyPiece_sum (R : Restoration ℂ n) (B : ℂ) (Y : Lattice)
    (p : Key) (V : Config Lattice n) :
    (∑ q : {p : ℕ × ℕ // p ∈ polyOrders},
      B ^ ((q.val.2 : ℤ) - q.val.1) * polyPiece R q.val Y p V) =
      R.polyRaw B Y p.1 p.2 V := by
  change _ = ∑ q ∈ polyOrders, B ^ ((q.2 : ℤ) - q.1) * polyPiece R q Y p V
  rw [← Finset.sum_attach polyOrders (fun q =>
    B ^ ((q.2 : ℤ) - q.1) * polyPiece R q Y p V), Finset.attach_eq_univ]

private theorem counter_decomposition (R : Restoration ℂ n) (Y : Lattice)
    (p : Key) (V : Config Lattice n) :
    R.counter Y p.1 p.2 V = R.testValue (R.raw Y p.1 p.2) +
      (∑ μ, (axisSquare μ Y V : ℂ) * R.testSlope μ Y (R.raw Y p.1 p.2)) +
        ∑ k, modelCoeff R k * modelPiece R k Y p V := by
  rw [Fintype.sum_option]
  simp only [modelCoeff, modelPiece, polyPiece_sum]
  exact counter_parts R Y p V

private theorem modelPiece_update_raw (R : Restoration ℂ n)
    (F : TermFamily ℂ n Lattice) (k : Option {p : ℕ × ℕ // p ∈ polyOrders})
    (Y : Lattice) (p : Key) (V : Config Lattice n) :
    modelPiece {R with raw := F} k Y p V = modelPiece R k Y p V := by
  cases R
  cases k <;> rfl

theorem counter_eq (Y : Lattice) (p : Key) (V : Config Lattice n) (z : ℂ) :
    (X.restoration (D z) h).counter Y p.1 p.2 V =
      rawCounter (X := X) (D := D) h Y p V z +
        ∑ k, modelCoeff (X.restoration (D z) h) k *
          modelPiece (X.restoration (D 0) h) k Y p V := by
  let R := X.restoration (D z) h
  let R₀ := X.restoration (D 0) h
  rw [counter_decomposition]
  change rawCounter h Y p V z + (∑ k, modelCoeff R k * modelPiece R k Y p V) =
    rawCounter h Y p V z + ∑ k, modelCoeff R k * modelPiece R₀ k Y p V
  apply congrArg (rawCounter h Y p V z + ·)
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (modelCoeff R k * ·)
  exact modelPiece_update_raw R₀ (X.onPlane (D z)).smoothOut k Y p V


theorem modelCoeff_bound (hb : 1 ≤ X.b) {z : ℂ}
    (hg : ‖(X.restoration (D z) h).strength - (X.b : ℂ)‖ ≤ X.b / 4) :
    ‖modelCoeff (X.restoration (D z) h)‖ ≤ 2 * X.b + 2 := by
  let R := X.restoration (D z) h
  have hshift : ‖R.shift‖ ≤ X.b / 4 := by
    change ‖(X.b : ℂ) + R.shift - (X.b : ℂ)‖ ≤ X.b / 4 at hg
    simpa only [add_sub_cancel_left] using hg
  have hlow : 1 / 2 ≤ ‖R.strength‖ := by
    have hh := norm_sub_norm_le (X.b : ℂ) R.strength
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ X.b),
      norm_sub_rev] at hh
    linarith
  have hhigh : ‖R.strength‖ ≤ 2 * X.b := by
    have hh := norm_sub_norm_le R.strength (X.b : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ X.b)] at hh
    linarith
  have hinv : ‖R.strength‖⁻¹ ≤ 2 := by
    have hp : 0 < ‖R.strength‖ := by linarith
    simpa using (inv_le_inv₀ hp (by norm_num : 0 < (1 : ℝ) / 2)).2 hlow
  refine (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2 * X.b + 2)).2 ?_
  intro k
  cases k with
  | none =>
    change ‖R.shift‖ ≤ _
    linarith
  | some q =>
    have hq := q.property
    simp [polyOrders] at hq
    change ‖R.strength ^ ((q.val.2 : ℤ) - q.val.1)‖ ≤ _
    rw [Complex.norm_zpow]
    rcases hq with hq | hq | hq | hq | hq <;>
      rw [hq] <;> norm_num <;> linarith

/-- Absolute summability at each strength and the raw disk majorants imply a uniform
counterterm majorant, including at untested spin configurations. -/
theorem counter_majorized {ι : Type} (Y : Lattice) (V : Config Lattice n)
    (key : ι → Key)
    (hb : 1 ≤ X.b)
    (hg : ∀ z ∈ U, ‖(X.restoration (D z) h).strength - (X.b : ℂ)‖ ≤ X.b / 4)
    (hv : DiskMajorized U (fun i z => value (X := X) (D := D) h Y (key i) z))
    (hs : ∀ μ, DiskMajorized U (fun i z => slope (X := X) (D := D) h Y μ (key i) z))
    (hf : ∀ z ∈ U, Summable fun i =>
      ‖(X.restoration (D z) h).counter Y (key i).1 (key i).2 V‖) :
    DiskMajorized U (fun i z => (X.restoration (D z) h).counter Y (key i).1 (key i).2 V) := by
  have hr : DiskMajorized U (fun i z => rawCounter (X := X) (D := D) h Y (key i) V z) := by
    simpa [rawCounter, Fin.sum_univ_two, add_assoc] using
      hv.add (((hs 0).const_mul (axisSquare 0 Y V : ℂ)).add
        ((hs 1).const_mul (axisSquare 1 Y V : ℂ)))
  let a := fun k i => modelPiece (X.restoration (D 0) h) k Y (key i) V
  let c := fun z => modelCoeff (X.restoration (D z) h)
  have hm : DiskMajorized U (fun i z => ∑ k, c z k * a k i) := by
    apply DiskMajorized.finite_coefficients a c (B := 2 * X.b + 2)
      (fun z hz => modelCoeff_bound h hb (hg z hz))
    intro z hz
    have hf' := (summable_norm_iff.mp (hf z hz)).sub
      (summable_norm_iff.mp (hr.summable_norm hz))
    apply hf'.norm.congr
    intro i
    rw [counter_eq h Y (key i) V z]
    simp [a, c]
  obtain ⟨N, hN, hn⟩ := hr.add hm
  refine ⟨N, hN, fun i z hz => ?_⟩
  change ‖(X.restoration (D z) h).counter Y (key i).1 (key i).2 V‖ ≤ N i
  rw [counter_eq h Y (key i) V z]
  exact hn i z hz

end DiskSums

end SigmaModel
