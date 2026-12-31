module

public import SigmaModel.Defs.Step.Over
public import SigmaModel.Proofs.Step.Symmetry.Square
public import SigmaModel.Proofs.Step.FormalContraction.Square

/-! Scalar and directional affine extraction for RestoreExponent (L2116–L2127). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical StepSymmetry FormalContraction

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev Key := Finset Lattice × Finset (EdgeOf Lattice)

private def translateKey (a : Lattice) : Key ≃ Key :=
  (Equiv.addRight a).finsetCongr.prodCongr
    ((Equiv.addRight a).prodCongr (Equiv.refl (Fin 2))).finsetCongr

private theorem translateKey_apply (a : Lattice) (p : Key) :
    translateKey a p = (p.1.image (· + a), p.2.image fun e => (e.1 + a, e.2)) := by
  apply Prod.ext
  · simp [translateKey, Equiv.finsetCongr_apply, Finset.map_eq_image]
  · simp [translateKey, Equiv.finsetCongr_apply, Finset.map_eq_image, Prod.map_def]

private def turnKey : Key ≃ Key :=
  quarterEquiv.finsetCongr.prodCongr (turnEdgeEquiv 0).finsetCongr

private theorem quarter_code (x : Lattice) :
    symMap (true, true, false) x = quarterTurn x := by
  rw [symMap_apply]
  funext i
  fin_cases i <;> simp [quarterTurn]

private theorem quarter_edge (e : EdgeOf Lattice) :
    symEdge (true, true, false) e = turnEdgeEquiv 0 e := by
  rcases e with ⟨x,i⟩
  fin_cases i
  · change (symMap (true, true, false) x, (1 : Fin 2)) = (quarterTurn x + 0, 1)
    rw [quarter_code, add_zero]
  · change (symMap (true, true, false) (x + unitStep 1), (0 : Fin 2)) =
      (quarterTurn x - unitStep 0 + 0, 0)
    have hu : quarterTurn (unitStep 1) = -unitStep 0 := by
      funext j
      fin_cases j <;> rfl
    rw [quarter_code, quarter_add, hu, add_zero, sub_eq_add_neg]

private theorem turnKey_apply (p : Key) :
    turnKey p = (p.1.image (symMap (true, true, false)),
      p.2.image (symEdge (true, true, false))) := by
  apply Prod.ext
  · change quarterEquiv.finsetCongr p.1 = _
    rw [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding]
    exact Finset.image_congr fun x _ => (quarter_code x).symm
  · change (turnEdgeEquiv 0).finsetCongr p.2 = _
    rw [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding]
    exact Finset.image_congr fun x _ => (quarter_edge x).symm

variable (R : Restoration 𝕜 n)

private theorem value_translate
    (hc : (⟨0, R.raw, 0⟩ : BulkPart 𝕜 n).IsCovariant R.sym)
    (Y : Lattice) (p : Key) :
    R.testValue (R.raw Y (translateKey Y p).1 (translateKey Y p).2) =
      R.testValue (R.raw 0 p.1 p.2) := by
  rw [translateKey_apply]
  simpa [Restoration.testValue] using
    (hc.translate Y 0 p.1 p.2 (fun _ => tilt R.frame 0)).1

private theorem slope_translate
    (hc : (⟨0, R.raw, 0⟩ : BulkPart 𝕜 n).IsCovariant R.sym)
    (Y : Lattice) (μ : Fin 2) (p : Key) :
    R.testSlope μ Y (R.raw Y (translateKey Y p).1 (translateKey Y p).2) =
      R.testSlope μ 0 (R.raw 0 p.1 p.2) := by
  rw [translateKey_apply]
  unfold Restoration.testSlope
  congr 1
  funext t
  simpa [Pi.add_apply] using
    (hc.translate Y 0 p.1 p.2 (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))).1

private theorem slope_turn
    (hc : (⟨0, R.raw, 0⟩ : BulkPart 𝕜 n).IsCovariant R.sym)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) (p : Key) :
    R.testSlope 1 0 (R.raw 0 (turnKey p).1 (turnKey p).2) =
      R.testSlope 0 0 (R.raw 0 p.1 p.2) := by
  have hγ : (true, true, false) ∈ R.sym := by rcases hs with h | h <;> rw [h] <;> decide
  rw [turnKey_apply]
  unfold Restoration.testSlope
  congr 1
  funext t
  have hz : symMap (true, true, false) (0 : Lattice) = 0 := by
    rw [quarter_code]
    funext i
    fin_cases i <;> rfl
  have hh := (hc.square (true, true, false) hγ 0 p.1 p.2
      (fun x => tilt R.frame (t * (x 1 - (0 : Lattice) 1 : ℤ)))).1
  rw [hz] at hh
  simpa [quarter_code, quarterTurn] using hh

theorem scalar_at
    (hc : (⟨0, R.raw, 0⟩ : BulkPart 𝕜 n).IsCovariant R.sym) (Y : Lattice) :
    (∑' p : Key, R.testValue (R.raw Y p.1 p.2)) = R.scalar := by
  rw [← (translateKey Y).tsum_eq (fun p => R.testValue (R.raw Y p.1 p.2))]
  simp only [value_translate R hc, Restoration.scalar]

theorem shift_at
    (hc : (⟨0, R.raw, 0⟩ : BulkPart 𝕜 n).IsCovariant R.sym)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) (Y : Lattice) (μ : Fin 2) :
    (∑' p : Key, R.testSlope μ Y (R.raw Y p.1 p.2)) = R.shift := by
  rw [← (translateKey Y).tsum_eq (fun p => R.testSlope μ Y (R.raw Y p.1 p.2))]
  simp only [slope_translate R hc]
  fin_cases μ
  · rfl
  · change (∑' p : Key, R.testSlope 1 0 (R.raw 0 p.1 p.2)) = _
    rw [← turnKey.tsum_eq (fun p => R.testSlope 1 0 (R.raw 0 p.1 p.2))]
    simp only [slope_turn R hc hs, Restoration.shift]

end SigmaModel.RestoreExponentProof

