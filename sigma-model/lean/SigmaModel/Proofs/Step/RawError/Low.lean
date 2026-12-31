module

public import SigmaModel.Proofs.Step.RawError.Gather
public import SigmaModel.Proofs.Step.RawError.BallFold
public import SigmaModel.Proofs.Step.RawError.Plane
public import SigmaModel.Proofs.Step.RawError.Singletons

/-! Low raw remainder on each torus, L2064–L2092, L2112–L2114. -/

public section

namespace SigmaModel.RawError

open scoped Classical

variable {n : ℕ} {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']

/-- Transport the plane comparison to the gathered torus ball and add the away estimate. -/
private theorem low_instance (X : StepOn 𝕜 n G G')
    (N : TermFamily 𝕜 n Lattice) (F : TermFamily 𝕜 n Lattice) (r : ℕ)
    (u s A B C : ℝ) (hu : 0 < u) (hs : 0 ≤ s)
    (hT : X.T'.Long (4 * (X.M' : ℝ) + 4)) (hN : N.IsRegular Periods.plane 8 X.M' u s C)
    (hAway : ((X.lowOut - X.smoothSingles - X.T'.foldTerms N).away X.T' X.M').NormLe
      X.T' r X.M' u s A)
    (hPlane : ∀ Y, Periods.plane.JetLe r u Y
      (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) (fun V =>
        F.gather Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
          (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V -
        N.gather Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
          (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V) B)
    (hTransport : ∀ Y V, (∀ e ∈ X.T'.bondsIn (X.T'.ball X.M' Y),
      ‖X.T'.diff V e‖ < 4 * u) →
      (X.lowOut - X.smoothSingles).gather X.T' X.M' Y
        (X.T'.ball X.M' Y) (X.T'.bondsIn (X.T'.ball X.M' Y)) V =
      F.gather Periods.plane X.M' (X.T'.lift Y)
        (Periods.plane.ball X.M' (X.T'.lift Y))
        (Periods.plane.bondsIn (Periods.plane.ball X.M' (X.T'.lift Y)))
        (fun x => V (X.T'.proj x))) (hB : 0 ≤ B) :
    ((X.lowOut - X.smoothSingles - X.T'.foldTerms N).gather X.T' X.M').NormLe
      X.T' r X.M' u s (A + Real.exp (2 * s) * B) := by
  apply normLe_gather_of_ball hs hAway _ hB
  intro Y
  have hI := (X.T'.ball_lift_images hT Y).2
  have hj := Periods.jetLe_of_lift_eq hu (hPlane (X.T'.lift Y))
    (T := X.T') (g := (X.lowOut - X.smoothSingles - X.T'.foldTerms N).gather
      X.T' X.M' Y (X.T'.ball X.M' Y) (X.T'.bondsIn (X.T'.ball X.M' Y))) ?_
  · simpa only [X.T'.proj_lift, hI] using hj
  intro V hV
  rw [CountTransfer.gather_sub]
  change (X.lowOut - X.smoothSingles).gather X.T' X.M' Y
    (X.T'.ball X.M' Y) (X.T'.bondsIn (X.T'.ball X.M' Y)) V -
    (X.T'.foldTerms N).gather X.T' X.M' Y (X.T'.ball X.M' Y)
      (X.T'.bondsIn (X.T'.ball X.M' Y)) V = _
  rw [hTransport Y V (by rwa [hI] at hV), TermFamily.fold_gather_ball hN hT]

/-- Joint thresholds for the local plane comparison and the regular nominal family. -/
private theorem plane_regular (hM : LowMoments.Stmt) (hK : LowKernels.Stmt)
    (hT : ModelTaylor.Stmt) (hS : LargeStep.Stmt) (hReg : NominalRegularity.Stmt)
    (n : ℕ) (Cl : StepClass) (s : ℝ) (hn : 3 ≤ n) (hc : Cl.IsValid) (hs : 0 ≤ s) :
    Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (r : ℕ) (δ κ : ℝ),
      X.Admits r δ κ D true → ∀ (e v : Amb n) (hf : IsFrame e v),
      let N := (X.restoration D hf).nominal (X.drop n : 𝕜) (X.increment n : 𝕜)
      N.IsRegular Periods.plane 8 X.M' X.u' s (K * X.eps ^ 2 * X.big ^ m) ∧
      ∀ Y, Periods.plane.JetLe r X.u' Y (Periods.plane.bondsIn (Periods.plane.ball X.M' Y))
        (fun V => ((X.onPlane D).lowOut - (X.onPlane D).smoothSingles).gather
          Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
          (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V -
          N.gather Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
            (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V)
          (K * X.eps ^ 6 * X.big ^ m) := by
  have hn2 : 2 ≤ n := by omega
  have h := (planeBounds hM hK hT hS n Cl hn hc).and hn2 (hReg n Cl s hn hc hs) ?_ ?_
  rotate_left
  · intro m m' K K' X hX hm hK hKK h 𝕜 _ D r δ κ hA e v hf Y
    exact ⟨(h 𝕜 D r δ κ hA e v hf Y).1,
      Tools.jetLe_mono (h 𝕜 D r δ κ hA e v hf Y).2
        (hX.error_le hm (by linarith) hKK (by positivity))⟩
  · intro m m' K K' X hX hm hK hKK h 𝕜 _ D e v hf
    exact (h 𝕜 D e v hf).mono (hX.error_le hm (by linarith) hKK (by positivity))
  exact h.mono hn2 fun _ _ _ _ _ ⟨hP, hR⟩ 𝕜 _ D r δ κ hA e v hf =>
    ⟨hR 𝕜 D e v hf, fun Y => (hP 𝕜 D r δ κ hA e v hf Y).2⟩

/-- Both low-order estimates, with the ball transported on the common lift. -/
theorem lowBounds (n : ℕ) (Cl : StepClass) (s : ℝ) (hn : 3 ≤ n) (hc : Cl.IsValid)
    (hs : 0 ≤ s) (hM : LowMoments.Stmt) (hK : LowKernels.Stmt)
    (hT : ModelTaylor.Stmt) (hS : LargeStep.Stmt) (hReg : NominalRegularity.Stmt)
    (hFold : FoldTermBound.Stmt) (hB : LowBallTransport.Stmt)
    (hO : OutputAgrees.Stmt) (hSingle : SmoothSinglesAgreement.Stmt)
    (hG : FoldGather.Stmt) (hF : FoldSmallCovariant.Stmt)
    (hAway : RawAwayBounds.Stmt) (hL : LowAway.Stmt) (hNom : NominalTerms.Stmt)
    (hI : StepIncrementBound.Stmt) (hE : ExpLogDisk.Stmt) :
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ m K r _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (hf : IsFrame e v),
      let N := (X₀.restoration D hf).nominal (X₀.drop n : 𝕜) (X₀.increment n : 𝕜)
      let F := ((X.lowOut - X.smoothSingles) - X.T'.foldTerms N).gather X.T' X.M'
      F.IsLocal X.T' r X₀.u' ∧ F.NormLe X.T' r X₀.M' X₀.u' s
        (K * X₀.eps ^ 6 * X₀.big ^ m / 2) := by
  have hn2 : 2 ≤ n := by omega
  have hP := plane_regular hM hK hT hS hReg n Cl s hn hc hs
  have hA := hAway hL hNom hI hS hG hFold hReg n Cl s hn hc hs
  have hB := hB hO hSingle hG hF n Cl hn hc
  have hAB := ForBulk.and hn2 hA hB ?_ ?_
  rotate_left
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hOv h e v hf
    exact (h e v hf).mono (hX.error_le hm (by linarith) hKK (by positivity))
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hOv h
    exact h
  have hBg := (backgroundLocal hE hS n Cl hn hc).forBulk hn2
  have hABg := ForBulk.and hn2 hAB hBg ?_ ?_
  rotate_left
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hOv ⟨hA, hB⟩
    exact ⟨fun e v hf => (hA e v hf).mono
      (hX.error_le hm (by linarith) hKK (by positivity)), hB⟩
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hOv h
    exact h
  have hAll := Uniformly.and hn2 hP hABg ?_ ?_
  rotate_left
  · intro m m' K K' X hX hm hK hKK h 𝕜 _ D r δ κ hA e v hf
    obtain ⟨hR, hJ⟩ := h 𝕜 D r δ κ hA e v hf
    exact ⟨hR.mono (hX.error_le hm (by linarith) hKK (by positivity)),
      fun Y => Tools.jetLe_mono (hJ Y) (hX.error_le hm (by linarith) hKK (by positivity))⟩
  · intro m m' K K' X₀ hX hm hK hKK h 𝕜 _ G G' _ _ D X r δ κ w hOv
    obtain ⟨⟨hA, hB⟩, hBg⟩ := h 𝕜 G G' D X r δ κ w (hOv.mono hKK)
    exact ⟨⟨fun e v hf => (hA e v hf).mono
      (hX.error_le hm (by linarith) hKK (by positivity)), hB⟩, hBg⟩
  let c := 8 + 2 * (1 + Real.exp (2 * s))
  refine hAll.step hS hn id id (fun _ _ => 1) (fun _ K => c * K)
    (fun _ K hK => ?_) ?_
  · have hc1 : 1 ≤ c := by dsimp [c]; linarith [Real.exp_pos (2 * s)]
    exact hK.trans (le_mul_of_one_le_left (by linarith) hc1)
  intro m K X₀ hK hLg ⟨hP, hABg⟩ 𝕜 _ G G' _ _ D X r δ κ w hOv e v hf
  let : Nonempty (Sph n) := ⟨tilt hf 0⟩
  have hc8 : 8 ≤ c := by dsimp [c]; linarith [Real.exp_pos (2 * s)]
  have hKK : K ≤ c * K := le_mul_of_one_le_left (by linarith) (by linarith)
  have hM1 : 1 ≤ X₀.M' := by
    exact_mod_cast (le_max_left 1 1).trans hLg.range.2
  have hw : 4 * (X₀.M' : ℝ) + 4 ≤ w := by
    have hM1' : (1 : ℝ) ≤ X₀.M' := by exact_mod_cast hM1
    have hK8 : 8 ≤ c * K := hc8.trans (le_mul_of_one_le_right (by linarith) hK)
    calc
      4 * (X₀.M' : ℝ) + 4 ≤ 8 * X₀.M' := by linarith
      _ ≤ c * K * X₀.M' := mul_le_mul_of_nonneg_right hK8 (by positivity)
      _ ≤ w := hOv.scale
  have hu : 0 < X₀.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  obtain ⟨⟨hA, hB⟩, hBg⟩ := hABg 𝕜 G G' D X r δ κ w (hOv.mono hKK)
  obtain ⟨hR, hP⟩ := hP 𝕜 D r δ κ (by rcases hOv with ⟨_, h, _, _, _, _⟩; exact h) e v hf
  have horder := hOv.regular.order
  have hlong := hOv.long.mono hw
  have hdata := hOv.data
  subst X₀
  dsimp only
  let N := (X.toStepData.restoration D hf).nominal (X.drop n : 𝕜) (X.increment n : 𝕜)
  have hNF := (hFold 𝕜 n G' X.T' 8 X.M' X.u' s _ N hu hs hR).1
  have hLoc := (TermFamily.isRegular_iff _).mp hNF
  have hlo : X.lowOut.IsLocal X.T' r X.u'  := hBg.1
  have hsi : X.smoothSingles.IsLocal X.T' r X.u'  := hBg.2
  refine ⟨gather_local (by omega) (local_sub (local_sub hlo hsi)
      (local_order hLoc.2.1 horder)), ?_⟩
  have hbig : 0 ≤ X.big := zero_le_one.trans hLg.normal.big
  have hbudget : 0 ≤ K * X.eps ^ 6 * X.big ^ m := by positivity
  have hb := low_instance X N _ r X.u' s _ _ _ hu hs hlong hR
    (hA e v hf) hP (hB hw) hbudget
  refine hb.mono ?_
  simp only [id_eq]
  calc
    _ = (1 + Real.exp (2 * s)) * (K * X.eps ^ 6 * X.big ^ m) := by ring
    _ ≤ (c / 2) * (K * X.eps ^ 6 * X.big ^ m) :=
      mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) hbudget
    _ = _ := by ring

end SigmaModel.RawError
