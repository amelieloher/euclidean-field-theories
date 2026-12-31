module

public import SigmaModel.Proofs.Pin.VerticalBounds.Transport
public import SigmaModel.Proofs.Pin.VerticalBounds.Fields
public import SigmaModel.Proofs.Pin.VerticalBounds.Rows
public import SigmaModel.Proofs.Pin.VerticalBounds.Square

/-! The two linear and the square estimates of PinVerticalBounds, L4632–L4641. -/

@[expose] public section

open scoped Matrix
namespace SigmaModel.PinVerticalProof

open Bg FormCalc CostFixedRotation Tools

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable {K a : ℝ} (M : TransportGeometry D X i K a)

def rotationConstant (n : ℕ) (K : ℝ) := (n + Real.sqrt n) * (4 * K)

def predictionMoment (x : X.Grp i) (h : LiftLabel (X.Grp (i + 1)) n → ℝ) (m : ℕ) :=
  ∑ Y, rowWeight M x Y * ‖liftAtSite h Y‖ ^ m

def edgeMoment (x : X.Grp i) (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :=
  ∑ e, edgeWeight M x e *
    ‖liftAtSite h (M.patch.U.tip e) - liftAtSite h e.1‖ ^ 2

omit [NeZero L] in
theorem predictionMoment_nonneg (x : X.Grp i) (h : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (m : ℕ) : 0 ≤ predictionMoment M x h m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (rowWeight_nonneg M _ _) (by positivity)

omit [NeZero L] in
theorem edgeMoment_nonneg (x : X.Grp i) (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    0 ≤ edgeMoment M x h :=
  Finset.sum_nonneg fun _ _ => by unfold edgeWeight; positivity

theorem transport_linear (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    ‖liftAtSite (D.pinTransport K X i q V h) x - ∑ Y, P M x Y • liftAtSite h Y‖ ≤
      rotationConstant n K * g M * Z M x q V * predictionMoment M x h 1 := by
  rw [transport_read M, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, predictionMoment, pow_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Y _
  by_cases hP : P M x Y = 0
  · simp [hP, rowWeight]
  · have hrot := rotated_sub_bound M x Y hP q V h
    have hC : 0 ≤ rotationConstant n K := by unfold rotationConstant; positivity [M.multiplier]
    have hZ : 0 ≤ Z M x q V := zero_le_one.trans (Z_one M x q V)
    have hg := (noise_pos M).le
    calc
      _ ≤ |P M x Y| * (rotationConstant n K * g M * Z M x q V *
          pathWeight M x Y * ‖liftAtSite h Y‖) :=
        mul_le_mul_of_nonneg_left hrot (abs_nonneg _)
      _ = (rotationConstant n K * g M * Z M x q V) *
          (|P M x Y| * pathWeight M x Y * ‖liftAtSite h Y‖) := by ring
      _ ≤ _ := by gcongr; exact rowWeight_ge_linear M x Y

/-- The projected transport difference is quadratic on the nonzero pin cutoff. -/
theorem projected_transport_sum {Cv : ℝ} (hCv : 0 < Cv)
    (hbound : ∀ (q V : Sph n), -1 < inner ℝ (V : Amb n) (q : Amb n) →
      ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = -h →
      soNormSq (verticalPart q (verticalPart V h) -
        verticalPart q (spinMatrix (shortestRotation V q) * h *
          (spinMatrix (shortestRotation V q))ᵀ)) ≤ Cv * dist q V ^ 4 * soNormSq h)
    (x : X.Grp i) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (h : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (hχ : D.pinCutoff X i x x (M.patch.s ^ 26) (M.patch.s / 3)
      (M.patch.s / 2) q V ≠ 0) :
    ‖∑ Y, P M x Y • (projectPlane (q x) (projectPlane (V Y) (liftAtSite h Y)) -
        projectPlane (q x) (rotatedVector M x Y q V h))‖ ≤
      81 * Real.sqrt Cv * g M ^ 2 * Z M x q V ^ 2 * predictionMoment M x h 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, predictionMoment, pow_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Y _
  by_cases hP : P M x Y = 0
  · simp [hP, rowWeight]
  · obtain ⟨hs, hc⟩ := unclipped_chord M x Y hP q V hχ
    have hsmall : dist (V Y) (q x) ≤ 1/4 := hs.trans (min_le_left _ _)
    have hinner : -1 < inner ℝ (V Y : Amb n) (q x : Amb n) := by
      have hi := Tools.inner_ge_half_of_chord (V Y) (q x) (by
        rw [← dist_eq_norm, ← Subtype.dist_eq]
        linarith [dist_comm (V Y) (q x)])
      linarith
    have he : rotation M x Y q V = shortestRotation (V Y : Amb n) (q x : Amb n) :=
      (pinRotation_bounds (delta_pos M x Y) (min_le_left _ _) (V Y) (q x)).2.2 hs
    have hb := projected_conjugate_error hCv hbound (q x) (V Y) hinner (liftAtSite h Y)
    rw [planeMatrix_site] at hb
    have hrot : ‖projectPlane (q x) (projectPlane (V Y) (liftAtSite h Y)) -
        projectPlane (q x) (rotatedVector M x Y q V h)‖ ≤
        Real.sqrt Cv * dist (q x) (V Y) ^ 2 * ‖liftAtSite h Y‖ := by
      simpa only [rotatedVector, he] using hb
    rw [dist_comm (q x) (V Y)] at hrot
    have hsq := pow_le_pow_left₀ dist_nonneg hc 2
    calc
      _ ≤ |P M x Y| * (Real.sqrt Cv * dist (V Y) (q x)^2 * ‖liftAtSite h Y‖) :=
        mul_le_mul_of_nonneg_left hrot (abs_nonneg _)
      _ ≤ |P M x Y| * (Real.sqrt Cv * (9 * g M * Z M x q V * pathWeight M x Y)^2 *
          ‖liftAtSite h Y‖) := by gcongr
      _ = _ := by unfold rowWeight; ring

/-- The vertical projection of the source minus transport, plus the diagonal
divergence and bracket bounds, controls the vertical correction in the recursion. -/
theorem correction_linear {Cv Cd : ℝ} (hCv : 0 < Cv) (hCd : 0 ≤ Cd)
    (hbound : ∀ (q V : Sph n), -1 < inner ℝ (V : Amb n) (q : Amb n) →
      ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = -h →
      soNormSq (verticalPart q (verticalPart V h) -
        verticalPart q (spinMatrix (shortestRotation V q) * h *
          (spinMatrix (shortestRotation V q))ᵀ)) ≤ Cv * dist q V ^ 4 * soNormSq h)
    (order : ℕ) (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (U : Config (X.Grp i) n → ℝ)
    (hT : PinPair (X.Grp (i + 1)) n) (wh wt : ℝ) (hwh : 0 ≤ wh) (hwt : 0 ≤ wt)
    (hL : 2 ≤ L) (hside : 2 * (L : ℝ) ≤ M.patch.s ^ 14)
    (hg : g M ≤ 1)
    (hDiv : ‖liftAtSite (pinVertical q (pinDiv U (fun r =>
      D.pinLocal order X i r V hT.1 hT.2) q)) x‖ ≤ Cd * g M ^ 2 * (wh + wt))
    (hBracket : X.LiftGood D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x (M.patch.s ^ 25)) q V →
      ‖liftAtSite (pinBracketTwo (D.kernel X i) hT.2 q V) x‖ ≤ wt) :
    ‖liftAtSite (D.pinStep order K X i U q V hT).1 x -
      liftAtSite (D.pinTransport K X i q V hT.1) x‖ ≤
      g M ^ 2 * Z M x q V ^ 2 * (81 * Real.sqrt Cv * predictionMoment M x hT.1 1 + Cd * wh) +
        (1 + Cd) * wt := by
  let H := D.pinTransport K X i q V hT.1
  let C := fun r => D.pinLocal order X i r V hT.1 hT.2
  let χ := D.pinCutoff X i x x (M.patch.s ^ 26) (M.patch.s / 3) (M.patch.s / 2) q V
  let B := pinBracketTwo (D.kernel X i) hT.2 q V
  let F := D.kernel X i q V *ᵥ pinVertical V hT.1
  have hχ := cutoff_bounds M.patch x q V
  have hZ : 1 ≤ Z M x q V := Z_one M x q V
  have hZ2 : 1 ≤ Z M x q V ^ 2 := one_le_pow₀ hZ
  have hg0 := (noise_pos M).le
  have hp := predictionMoment_nonneg M x hT.1 1
  have hstep : liftAtSite (D.pinStep order K X i U q V hT).1 x - liftAtSite H x =
      χ • liftAtSite (pinVertical q (F + B - pinDiv U C q - H)) x := by
    apply PiLp.ext
    intro τ
    change H (x,τ) + χ * pinVertical q (F + B - pinDiv U C q - H) (x,τ) - H (x,τ) = _
    change H (x,τ) + χ * pinVertical q (F + B - pinDiv U C q - H) (x,τ) - H (x,τ) =
      χ * pinVertical q (F + B - pinDiv U C q - H) (x,τ)
    ring
  rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ.1.1]
  change χ * _ ≤ _
  by_cases hz : χ = 0
  · rw [hz, zero_mul]
    positivity
  have hB := hBracket (cutoff_good M.patch x q V hz)
  have hker := (LiftOneHorizontal.proof D M.patch.phi hL M.patch.grid
    (Real.lt_log_iff_exp_lt M.patch.strength_pos |>.mp (by linarith [M.patch.log])) hside).2
      X i M.patch.period q V x
  have hF := kernel_vertical q (D.kernel X i q V) (P M) (pinVertical V hT.1) x hker
  have hs : liftAtSite (pinVertical q (F + B - pinDiv U C q - H)) x =
      (∑ Y, P M x Y • (projectPlane (q x) (projectPlane (V Y) (liftAtSite hT.1 Y)) -
        projectPlane (q x) (rotatedVector M x Y q V hT.1))) +
      projectPlane (q x) (liftAtSite B x) - liftAtSite (pinVertical q (pinDiv U C q)) x := by
    rw [projectPlane_site, ← siteRead_eq x]
    change ((projectPlane (q x)).comp (siteRead x)) (F + B - pinDiv U C q - H) = _
    simp only [map_sub, map_add, LinearMap.comp_apply, siteRead_eq, ← projectPlane_site]
    change liftAtSite (pinVertical q (D.kernel X i q V *ᵥ pinVertical V hT.1)) x +
      liftAtSite (pinVertical q B) x - liftAtSite (pinVertical q (pinDiv U C q)) x -
      liftAtSite (pinVertical q H) x = _
    rw [hF, projectPlane_site q H, transport_read M, map_sum]
    simp_rw [map_smul, projectPlane_site V hT.1, smul_sub, Finset.sum_sub_distrib,
      projectPlane_site q B]
    abel
  rw [hs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hχ.1.2).trans ?_
  have hmain := projected_transport_sum M hCv hbound x q V hT.1 hz
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add hmain ((projectPlane_contract _ _).trans hB)) hDiv).trans ?_
  have hg2 := pow_le_pow_left₀ hg0 hg 2
  have h₁ : Cd * g M ^ 2 * wh ≤ g M ^ 2 * Z M x q V ^ 2 * (Cd * wh) := by
    calc
      _ = (g M ^ 2 * (Cd * wh)) := by ring
      _ ≤ g M ^ 2 * (Z M x q V ^ 2 * (Cd * wh)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hZ2) (by positivity)
      _ = _ := by ring
  have h₂ : Cd * g M ^ 2 * wt ≤ Cd * wt := by
    calc
      _ ≤ Cd * 1 ^ 2 * wt := by gcongr
      _ = _ := by ring
  nlinarith only [h₁, h₂]

omit [NeZero L] in
/-- Telescoping the outgoing field against the weighted squared gradient. -/
theorem outgoing_difference (x : X.Grp i) (Y : X.Grp (i + 1))
    (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    ‖liftAtSite h Y - liftAtSite h (parent M.patch x)‖ ^ 2 ≤
      4 * pathWeight M x Y ^ 2 * edgeMoment M x h := by
  have ha : 0 ≤ a * L := by positivity [M.rate]
  have hd := edge_difference_sq M.patch.U (liftAtSite h) (parent M.patch x) Y ha
  change _ ≤ 4 * (1 + r M x Y)^2 * Real.exp (a * L * r M x Y) * edgeMoment M x h at hd
  refine hd.trans ?_
  unfold pathWeight
  rw [mul_pow]
  have he : Real.exp (a * L * r M x Y) ≤ Real.exp (a * L * (3 + r M x Y))^2 := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have hr := Tools.dist_nonneg M.patch.U (parent M.patch x) Y
    change 0 ≤ r M x Y at hr
    nlinarith only [mul_nonneg ha hr, ha]
  calc
    _ ≤ 4 * (1 + r M x Y)^2 * Real.exp (a * L * (3 + r M x Y))^2 *
        edgeMoment M x h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
        (edgeMoment_nonneg M x h)
    _ = _ := by ring

/-- The signed prediction average has a square error of order the squared
spatial difference and the squared chord weight. -/
theorem transport_square (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : LiftLabel (X.Grp (i + 1)) n → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hrow : ∑ Y, rowWeight M x Y ≤ B)
    (hP : ∑ Y, P M x Y = 1) :
    |‖liftAtSite (D.pinTransport K X i q V h) x‖ ^ 2 -
        ∑ Y, P M x Y * ‖liftAtSite h Y‖ ^ 2| ≤
      16 * B ^ 2 * edgeMoment M x h +
        (4 * B * rotationConstant n K ^ 2) * g M ^ 2 * Z M x q V ^ 2 *
          predictionMoment M x h 2 := by
  let u := fun Y => rotatedVector M x Y q V h
  let v := liftAtSite h (parent M.patch x)
  let c := rotationConstant n K
  have hc : 0 ≤ c := by unfold c rotationConstant; positivity [M.multiplier]
  have hZ : 0 ≤ Z M x q V := zero_le_one.trans (Z_one M x q V)
  have hg := (noise_pos M).le
  have hrow' : ∑ Y, |P M x Y| ≤ B :=
    (Finset.sum_le_sum fun Y _ => rowWeight_ge_abs M x Y).trans hrow
  have hs : (∑ Y, P M x Y * ‖liftAtSite h Y‖ ^ 2) =
      ∑ Y, P M x Y * ‖u Y‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro Y _
    change P M x Y * ‖liftAtSite h Y‖ ^ 2 =
      P M x Y * ‖rotatedVector M x Y q V h‖ ^ 2
    rw [rotated_norm]
  rw [transport_read M, hs]
  have hmain := signed_square_bound (P M x) u v hP hrow'
  refine hmain.trans ?_
  have hpoint (Y : X.Grp (i + 1)) : |P M x Y| * ‖u Y - v‖ ^ 2 ≤
      (2 * c ^ 2 * g M ^ 2 * Z M x q V ^ 2) *
        (rowWeight M x Y * ‖liftAtSite h Y‖ ^ 2) +
      8 * rowWeight M x Y * edgeMoment M x h := by
    by_cases hy : P M x Y = 0
    · simp [hy, rowWeight]
    · have hd := rotated_sub_bound M x Y hy q V h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
      have hh := norm_sub_le_norm_sub_add_norm_sub (u Y) (liftAtSite h Y) v
      have htri : ‖u Y - v‖ ^ 2 ≤ 2 * (‖u Y - liftAtSite h Y‖ ^ 2 +
          ‖liftAtSite h Y - v‖ ^ 2) := by
        nlinarith [sq_nonneg (‖u Y - liftAtSite h Y‖ - ‖liftAtSite h Y - v‖),
          mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ ‖u Y - v‖ +
            ‖u Y - liftAtSite h Y‖ + ‖liftAtSite h Y - v‖ by positivity)]
      calc
        _ ≤ |P M x Y| * (2 * (‖u Y - liftAtSite h Y‖^2 + ‖liftAtSite h Y - v‖^2)) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ ≤ |P M x Y| * (2 * (((n + Real.sqrt n) * (4 * K)) * g M * Z M x q V *
            pathWeight M x Y * ‖liftAtSite h Y‖)^2 +
            8 * pathWeight M x Y ^ 2 * edgeMoment M x h) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hgrad := outgoing_difference M x Y h
          change ‖liftAtSite h Y - v‖ ^ 2 ≤ _ at hgrad
          change ‖u Y - liftAtSite h Y‖ ^ 2 ≤ _ at hsq
          linarith only [hsq, hgrad]
        _ = _ := by unfold rowWeight c rotationConstant; ring
  have hsum := Finset.sum_le_sum (fun Y (_ : Y ∈ Finset.univ) => hpoint Y)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have hh : (∑ Y, |P M x Y| * ‖u Y - v‖ ^ 2) ≤
      (2 * c ^ 2 * g M ^ 2 * Z M x q V ^ 2) * predictionMoment M x h 2 +
      8 * B * edgeMoment M x h := by
    refine hsum.trans ?_
    change (2 * c ^ 2 * g M ^ 2 * Z M x q V ^ 2) * predictionMoment M x h 2 +
      (8 * ∑ Y, rowWeight M x Y) * edgeMoment M x h ≤ _
    gcongr
    exact edgeMoment_nonneg M x h
  calc
    _ ≤ 2 * B * ((2 * c ^ 2 * g M ^ 2 * Z M x q V ^ 2) * predictionMoment M x h 2 +
        8 * B * edgeMoment M x h) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by unfold c; ring

end
end SigmaModel.PinVerticalProof
