module

public import SigmaModel.Proofs.Pin.VerticalBounds.Pointwise

/-! Combining the prediction and local tensor majorants of PinVerticalBounds,
L4632–L4641, with a common row budget. -/

public section

open scoped Matrix NNReal
namespace SigmaModel.PinVerticalProof

open Bg FormCalc

noncomputable section

def transportWeightConstant (n : ℕ) (K Cv Bp : ℝ) :=
  rotationConstant n K + 81 * Real.sqrt Cv + 4 * Bp * rotationConstant n K ^ 2

def transportBudget (n : ℕ) (K Cv Cd Bp Be Bl : ℝ) :=
  1 + transportWeightConstant n K Cv Bp * Bp + Cd * Bl +
    16 * Bp ^ 2 * (2 * Be) + (1 + Cd) * Bl

theorem weightConstant_nonneg {n : ℕ} {K Cv Bp : ℝ} (hK : 0 ≤ K) (hBp : 0 ≤ Bp) :
    0 ≤ transportWeightConstant n K Cv Bp := by
  unfold transportWeightConstant rotationConstant
  positivity

theorem transportBudget_pos {n : ℕ} {K Cv Cd Bp Be Bl : ℝ}
    (hK : 0 ≤ K) (hCd : 0 ≤ Cd) (hBp : 0 ≤ Bp) (hBe : 0 ≤ Be) (hBl : 0 ≤ Bl) :
    0 < transportBudget n K Cv Cd Bp Be Bl := by
  unfold transportBudget
  have := weightConstant_nonneg (n := n) (Cv := Cv) hK hBp
  positivity

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable {K a : ℝ} (M : TransportGeometry D X i K a)

/-- The diagonal tensor norm is exactly its block norm. -/
theorem diagonal_block_norm {G : Type} (C : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (x : G) :
    Real.sqrt (∑ a : RotPlane n, ∑ b : RotPlane n, C (x,a) (x,b)^2) = ‖pinBlock C x x‖ := by
  rw [PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
  simp [pinBlock, Real.norm_eq_abs, sq_abs]

theorem majorants_of_pointwise {Cv Cd Bp Be Bl : ℝ}
    (hCv : 0 < Cv) (hCd : 0 ≤ Cd) (hBp : 0 ≤ Bp) (hBe : 0 ≤ Be) (hBl : 0 ≤ Bl)
    (hL : 2 ≤ L) (hside : 2 * (L : ℝ) ≤ M.patch.s ^ 14) (hg : g M ≤ 1)
    (hbound : ∀ (q V : Sph n), -1 < inner ℝ (V : Amb n) (q : Amb n) →
      ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = -h →
      soNormSq (verticalPart q (verticalPart V h) -
        verticalPart q (spinMatrix (shortestRotation V q) * h *
          (spinMatrix (shortestRotation V q))ᵀ)) ≤ Cv * dist q V ^ 4 * soNormSq h)
    (hdiag : ∀ (U : Config (X.Grp i) n → ℝ), PinSmooth U →
      ∀ (C : Config (X.Grp i) n → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ),
      (∀ q, PinAlternating (C q) ∧ PinHorizontal q (C q)) →
      (∀ a b, PinSmooth (fun q => C q a b)) →
      ∀ q x, ‖liftAtSite (pinVertical q (pinDiv U C q)) x‖ ≤ Cd *
        Real.sqrt (∑ a : RotPlane n, ∑ b : RotPlane n, (C q (x,a) (x,b))^2))
    (hrow : ∀ x, ∑ Y, rowWeight M x Y ≤ Bp)
    (hedge : ∀ x, ∑ e, edgeWeight M x e ≤ 2 * Be)
    (hmass : ∀ x, ∑ Y, P M x Y = 1)
    (order : ℕ) (hpatch : PinPatchCoefficients D order X i)
    (hlocal : PinLocalMajorized D order X i Bl) :
    PinTransportMajorized D order X i K a (transportBudget n K Cv Cd Bp Be Bl) := by
  classical
  obtain ⟨w, w₂, hw, hw₂, hlocal⟩ := hlocal
  let Cw := transportWeightConstant n K Cv Bp
  have hK : 0 ≤ K := by linarith [M.multiplier]
  have hCw : 0 ≤ Cw := weightConstant_nonneg hK hBp
  let W : X.Grp i → X.Grp (i + 1) → ℝ≥0 := fun x Y =>
    ⟨Cw * rowWeight M x Y + Cd * (w x Y : ℝ),
      add_nonneg (mul_nonneg hCw (rowWeight_nonneg M x Y)) (by positivity)⟩
  let W₁ : X.Grp i → EdgeOf (X.Grp (i + 1)) → ℝ≥0 := fun x e =>
    ⟨16 * Bp ^ 2 * edgeWeight M x e, by unfold edgeWeight; positivity⟩
  let W₂ : X.Grp i → EdgeOf (X.Grp (i + 1)) → EdgeOf (X.Grp (i + 1)) → ℝ≥0 :=
    fun x e f => ⟨(1 + Cd) * (w₂ x e f : ℝ), by positivity⟩
  have hW (x : X.Grp i) (f : X.Grp (i + 1) → ℝ) :
      (∑ Y, (W x Y : ℝ) * f Y) = Cw * (∑ Y, rowWeight M x Y * f Y) +
        Cd * ∑ Y, (w x Y : ℝ) * f Y := by
    change (∑ Y, (Cw * rowWeight M x Y + Cd * (w x Y : ℝ)) * f Y) = _
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hW₁ (x : X.Grp i) (f : EdgeOf (X.Grp (i + 1)) → ℝ) :
      (∑ e, (W₁ x e : ℝ) * f e) = 16 * Bp ^ 2 * ∑ e, edgeWeight M x e * f e := by
    change (∑ e, 16 * Bp ^ 2 * edgeWeight M x e * f e) = _
    simp only [mul_assoc, ← Finset.mul_sum]
  have hW₂ (x : X.Grp i) (f : EdgeOf (X.Grp (i + 1)) → EdgeOf (X.Grp (i + 1)) → ℝ) :
      (∑ e, ∑ f', (W₂ x e f' : ℝ) * f e f') =
        (1 + Cd) * ∑ e, ∑ f', (w₂ x e f' : ℝ) * f e f' := by
    change (∑ e, ∑ f', (1 + Cd) * (w₂ x e f' : ℝ) * f e f') = _
    simp only [mul_assoc, ← Finset.mul_sum]
  refine ⟨W, W₁, W₂, ?_, ?_, ?_, ?_⟩
  · intro x
    have he := hW x (fun _ => 1)
    simp only [mul_one] at he
    rw [he]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hrow x) hCw)
      (mul_le_mul_of_nonneg_left (hw x) hCd)
    unfold transportBudget
    change _ ≤ 1 + Cw * Bp + Cd * Bl + 16 * Bp ^ 2 * (2 * Be) + (1 + Cd) * Bl
    linarith only [h, show 0 ≤ 16 * Bp ^ 2 * (2 * Be) by positivity,
      show 0 ≤ (1 + Cd) * Bl by positivity]
  · intro x
    have he := hW₁ x (fun _ => 1)
    simp only [mul_one] at he
    rw [he]
    have h := mul_le_mul_of_nonneg_left (hedge x) (show 0 ≤ 16 * Bp ^ 2 by positivity)
    unfold transportBudget
    change _ ≤ 1 + Cw * Bp + Cd * Bl + 16 * Bp ^ 2 * (2 * Be) + (1 + Cd) * Bl
    linarith only [h, show 0 ≤ Cw * Bp by positivity, show 0 ≤ Cd * Bl by positivity,
      show 0 ≤ (1 + Cd) * Bl by positivity]
  · intro x
    have he := hW₂ x (fun _ _ => 1)
    simp only [mul_one] at he
    rw [he]
    have h := mul_le_mul_of_nonneg_left (hw₂ x) (show 0 ≤ 1 + Cd by positivity)
    unfold transportBudget
    change _ ≤ 1 + Cw * Bp + Cd * Bl + 16 * Bp ^ 2 * (2 * Be) + (1 + Cd) * Bl
    linarith only [h, show 0 ≤ Cw * Bp by positivity, show 0 ≤ Cd * Bl by positivity,
      show 0 ≤ 16 * Bp ^ 2 * (2 * Be) by positivity]
  · intro q V U hT hU halt x
    dsimp only
    let h := hT.1
    let T := hT.2
    let wh := ∑ Y, (w x Y : ℝ) * ‖liftAtSite h Y‖
    let wt := ∑ e, ∑ f, (w₂ x e f : ℝ) * ‖pinMixedGrad (X.per (i+1)) T e f‖
    have hwh : 0 ≤ wh := Finset.sum_nonneg fun _ _ => by positivity
    have hwt : 0 ≤ wt := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hg0 := (noise_pos M).le
    have hZ := zero_le_one.trans (Z_one M x q V)
    have hCrot : 0 ≤ rotationConstant n K := by unfold rotationConstant; positivity
    have hdom (m : ℕ) :
        (∑ Y, (W x Y : ℝ) * ‖liftAtSite h Y‖^m) =
        Cw * predictionMoment M x h m + Cd * ∑ Y, (w x Y : ℝ) * ‖liftAtSite h Y‖^m :=
      hW x _
    have hd1 : rotationConstant n K * predictionMoment M x h 1 ≤
        ∑ Y, (W x Y : ℝ) * ‖liftAtSite h Y‖ := by
      have he := hdom 1
      simp only [pow_one] at he
      rw [he]
      exact (mul_le_mul_of_nonneg_right (by
        unfold Cw transportWeightConstant
        linarith [show 0 ≤ 81 * Real.sqrt Cv by positivity,
          show 0 ≤ 4 * Bp * rotationConstant n K^2 by positivity])
        (predictionMoment_nonneg M x h 1)).trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨hlocalC, hlocalB⟩ := hlocal q V hT halt x
    obtain ⟨hC, hCs⟩ := pinLocal_horizontal_smooth hpatch V h T
    have hDiv := hdiag U hU _ hC hCs q x
    rw [diagonal_block_norm] at hDiv
    have hDiv' : ‖liftAtSite (pinVertical q (pinDiv U
        (fun r => D.pinLocal order X i r V h T) q)) x‖ ≤ Cd * g M^2 * (wh+wt) := by
      refine hDiv.trans ?_
      calc
        _ ≤ Cd * (∑ y, ‖pinBlock (D.pinLocal order X i q V h T) x y‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) hCd
        _ ≤ Cd * (g M ^ 2 * (wh + wt)) := mul_le_mul_of_nonneg_left hlocalC hCd
        _ = _ := by ring
    have hd2 : 81 * Real.sqrt Cv * predictionMoment M x h 1 + Cd * wh ≤
        ∑ Y, (W x Y : ℝ) * ‖liftAtSite h Y‖ := by
      have he := hdom 1
      simp only [pow_one] at he
      rw [he]
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_right _ (predictionMoment_nonneg M x h 1)
      unfold Cw transportWeightConstant
      linarith [show 0 ≤ 4 * Bp * rotationConstant n K ^ 2 by positivity]
    have hd3 : (4 * Bp * rotationConstant n K^2) * predictionMoment M x h 2 ≤
        ∑ Y, (W x Y : ℝ) * ‖liftAtSite h Y‖^2 := by
      rw [hdom 2]
      exact (mul_le_mul_of_nonneg_right (by
        unfold Cw transportWeightConstant
        linarith [show 0 ≤ 81 * Real.sqrt Cv by positivity])
        (predictionMoment_nonneg M x h 2)).trans (le_add_of_nonneg_right (by positivity))
    have he : (∑ e, (W₁ x e : ℝ) * ‖liftSpatialGrad (X.per (i+1)).step
        (fun y (_ : Unit) => liftAtSite h y) e ()‖^2) = 16 * Bp ^ 2 * edgeMoment M x h := by
      rw [hW₁]
      rfl
    have ht : (∑ e, ∑ f, (W₂ x e f : ℝ) * ‖pinMixedGrad (X.per (i+1)) T e f‖) =
        (1 + Cd) * wt := hW₂ x _
    refine ⟨(transport_linear M x q V h).trans ?_, ?_, ?_⟩
    · change _ ≤ g M * Z M x q V * _
      calc
        _ = g M * Z M x q V * (rotationConstant n K * predictionMoment M x h 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd1 (by positivity)
    · refine (correction_linear M hCv hCd hbound order x q V U hT wh wt hwh hwt hL hside hg
          hDiv' hlocalB).trans ?_
      rw [ht]
      change _ ≤ g M^2 * Z M x q V^2 * _ + _
      exact add_le_add
        (mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ g M^2 * Z M x q V^2)) le_rfl
    · refine (transport_square M x q V h hBp (hrow x) (hmass x)).trans ?_
      rw [he]
      change _ ≤ 16 * Bp^2 * edgeMoment M x h + g M^2 * Z M x q V^2 * _
      apply add_le_add le_rfl
      calc
        _ = g M^2 * Z M x q V^2 *
          ((4 * Bp * rotationConstant n K^2) * predictionMoment M x h 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd3 (by positivity)

end
end SigmaModel.PinVerticalProof
