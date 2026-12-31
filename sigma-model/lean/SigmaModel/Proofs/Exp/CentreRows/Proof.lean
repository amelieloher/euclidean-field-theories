module

public import SigmaModel.Statements.Exp.PredictionAssembly
public import SigmaModel.Proofs.Exp.CentreRows.Jet
public import SigmaModel.Proofs.Exp.CentreMean.Proof
import SigmaModel.Proofs.Exp.Precision.Precision
import SigmaModel.Proofs.Obs.Window.Bounds
import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-!
# CentreRows and CentreBounds (L1324–L1329, L1341–L1344, L1361)

Use the local affine stencil estimate of CentreMean. For the residual, follow the
three nonzero links from a selected row through the two free sites to the affine
row read by the mean. They stay in the original block's good neighbourhood.
-/

public section

open scoped Matrix

namespace SigmaModel.ExpCentreRows

open ExpCentreMean

private theorem at_to_place {𝕜 : Type} [RCLike 𝕜] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] {n : ℕ} (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} {o : G'}
    (ho : X.IsRowAt h o) :
    PlaceWithin X.T ((X.g.side : ℝ) + 1) (X.g.blockPlace (X.T'.lift o))
      (affinePlace X h) := by
  cases h with
  | inl r =>
    rcases ho with he | he
    · have hp := site_parent_within hg hc r.2.1
      rw [he] at hp
      exact hp.symm.trans (fine_base_within r.2)
    · have hp := site_parent_within hg hc (X.T.tip r.2)
      rw [he] at hp
      exact hp.symm.trans (fine_tip_within r.2)
  | inr Y =>
    change Y = o at ho
    subst Y
    apply PlaceWithin.of_plane
    simp [affinePlace, rowPlace, placeDist, euclNorm]
    positivity

private theorem residual_local {𝕜 : Type} [RCLike 𝕜] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] {n : ℕ} (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {o : G'} {h k : RowOf G ⊕ G'} (ho : X.IsRowAt h o) {x y : G}
    (hx : X.rowK h x ≠ 0) (hxy : X.covK s.B s.m x y ≠ 0)
    (hy : X.rowK k y ≠ 0) :
    PlaceWithin X.T (X.M / 20 : ℝ) (X.g.blockPlace (X.T'.lift o)) (affinePlace X k) := by
  have h₀ := at_to_place X hg hc ho
  have h₁ := rowK_within X hg hc havg hx
  have h₂ := cov_within X s hxy
  have h₃ := rowK_within X hg hc havg hy
  apply (((h₀.trans h₁).trans h₂).trans h₃.symm).mono
  linarith [range_le X, cutRange_le X]

private theorem fromRotation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {b : ℝ}
    (h : RotationBound f b) : BoundedJet f b := by
  exact BoundedJet.mk_of_bounds h.1.contDiffAt (fun j hj => by simpa using h.2 j hj)

section Rows

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem residual_smooth {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m)
    {m : ℕ} (A : Fin m → G' → Skew n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.resid {s with V := rotateSpins A z s.V} h) := by
  classical
  unfold StepOn.resid StepOn.affineAt
  apply ContDiff.add _ (affine_smooth X s A hg hc hh)
  change ContDiff ℝ (⊤ : ℕ∞) (fun z => ∑ x ∈ X.free s.B s.m,
    X.rowK h x • X.mu {s with V := rotateSpins A z s.V} x)
  apply ContDiff.sum
  intro x hx
  simp only [StepOn.mu, hx, dite_true, tangentMean, StepOn.matD, StepOn.matC]
  apply ContDiff.const_smul
  apply ContDiff.neg
  apply tang_smooth (rotatedSpin_smooth A s.V _)
  apply ContDiff.sum (s := (Finset.univ : Finset (X.free s.B s.m)))
  intro y _
  apply ContDiff.const_smul
  apply tang_smooth (rotatedSpin_smooth A s.V _)
  exact ContDiff.sum (s := (Finset.univ : Finset (X.rows s.B s.m))) fun k _ =>
    (affine_smooth X s A hg hc k.property).const_smul _

private theorem residual_jet {B C a : ℝ} (ha : 0 ≤ a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hK : KernelBudgets X B) {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hw : 0 < X.u') (hw' : 8 * X.u' ≤ 1)
    {o : G'} {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) (ho : X.IsRowAt h o)
    {m : ℕ} (hm : m ≤ 8) (A : Fin m → G' → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖)
    (hcov : ∀ x, ∑ y ∈ X.free s.B s.m, |X.covK s.B s.m x y| ≤ C)
    (hAffine : ∀ k ∈ X.rows s.B s.m,
      PlaceWithin X.T (X.M / 20 : ℝ) (X.g.blockPlace (X.T'.lift o)) (affinePlace X k) →
      BoundedJet (fun z => X.affine {s with V := rotateSpins A z s.V} k) a) :
    BoundedJet (fun z => X.resid {s with V := rotateSpins A z s.V} h)
      ((B * (262145 ^ 2 * C * B) + 1) * a) := by
  classical
  let I := X.free s.B s.m
  let J := X.rows s.B s.m
  let D (k : J) (x : I) := X.rowK k x
  let Q (x y : I) := X.covK s.B s.m x y
  let p (x : I) (z : Fin m → ℝ) : Amb n := X.parent (rotateSpins A z s.V) x
  let f (k : J) (z : Fin m → ℝ) := X.affine {s with V := rotateSpins A z s.V} k
  let r : J := ⟨h, hh⟩
  have hp (x : I) : BoundedJet (p x) 2 :=
    fromRotation (rotatedSpin_bound A s.V _ hw hw' hm (fun i => hA i _))
  have hr : ∑ x : I, |D r x| ≤ B := by
    simpa only [D, r, sum_subtype_abs] using hK.row h I
  have hcol (y : I) : ∑ k : J, |D k y| ≤ B := by
    change ∑ k : J, |X.rowK k y| ≤ B
    rw [sum_subtype_abs J (fun k => X.rowK k y)]
    exact hK.col y J
  have hcv (x : I) : ∑ y : I, |Q x y| ≤ C := by
    simpa only [Q, sum_subtype_abs] using hcov x
  have hnear := (at_to_place X hg.lawful hc ho).mono
    (show (X.g.side : ℝ) + 1 ≤ X.M / 20 by linarith)
  have H := residualBound D Q p f r ha (zero_le_one.trans hB) hC hp hr hcol hcv
    (hAffine h hh hnear)
    (fun x y k hx hxy hy => hAffine k k.property
      (residual_local X s hg.lawful hc havg hM ho hx hxy hy))
  convert H using 1
  funext z
  simp only [StepOn.resid, StepOn.affineAt, StepOn.mu, StepOn.matD, StepOn.matC,
    tangentMean, D, Q, p, f, r]
  rw [Finset.sum_subtype (X.free s.B s.m) (fun _ => Iff.rfl)]
  apply congrArg (fun v : Amb n => v + X.affine {s with V := rotateSpins A z s.V} h)
  exact Finset.sum_congr rfl fun x _ => by simp [x.property, I, J]

end Rows

private theorem range_lower (X : StepData) {r₀ : ℝ}
    (h : 100000 * (max r₀ 0 + 1) ≤ X.M) : r₀ ≤ X.range := by
  have hm := Nat.mod_lt X.M (by decide : 0 < 10 ^ 5)
  have he : X.M % (10 ^ 5) + 100000 * X.range = X.M := Nat.mod_add_div _ _
  have hm' : ((X.M % (10 ^ 5) : ℕ) : ℝ) < 100000 := by exact_mod_cast hm
  have he' : ((X.M % (10 ^ 5) : ℕ) : ℝ) + 100000 * (X.range : ℝ) = X.M := by
    exact_mod_cast he
  linarith [le_max_left r₀ 0]

private theorem local_scales {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {P : ℝ}
    (hP : 0 ≤ P) (R : ℝ) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ k : ℕ, 1 ≤ k →
      R ≤ (stepM n L H k : ℝ) ∧ 0 < stepU n L H P k ∧ 0 < stepU n L H P (k-1) ∧
      stepU n L H P (k-1) ≤ 2 * stepU n L H P k ∧
      8 * stepU n L H P (k-1) ≤ 1 := by
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 R))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 8))
  refine ⟨max (max A B) (max 2 (stiffGamma n L)), fun H hH k hk => ?_⟩
  have hH₂ : 2 ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHγ : stiffGamma n L ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  let t := stepH n L H k
  let v := stepH n L H (k - 1)
  have ht : H ≤ t := le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))
  have hv : H ≤ v := le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))
  have ht₀ : 0 < t := by linarith
  have hv₀ : 0 < v := by linarith
  have htv : t = v + stiffGamma n L := by
    simp only [t, v, stepH, Nat.cast_sub hk, Nat.cast_one]
    ring
  have hvlog : 1 ≤ Real.log v := (le_max_left _ _).trans
    (hA v ((le_max_left _ _).trans ((le_max_left _ _).trans (hH.trans hv))))
  have htlog : max 1 R ≤ Real.log t :=
    hA t ((le_max_left _ _).trans ((le_max_left _ _).trans (hH.trans ht)))
  have hvpow : Real.log v ^ P ≤ Real.log t ^ P :=
    Real.rpow_le_rpow (by linarith) (Real.log_le_log hv₀ (by linarith)) hP
  have hsqrt : √t ≤ 2 * √v := by
    have h := Real.sqrt_le_sqrt (show t ≤ 4 * v by linarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    exact h
  have htlog₀ : 0 < Real.log t := by linarith [le_max_left (1 : ℝ) R]
  have hvlog₀ : 0 < Real.log v := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := Nat.le_ceil (Real.log t ^ 2)
    have hR := (le_max_right _ _).trans htlog
    have h₁ := (le_max_left _ _).trans htlog
    change R ≤ (⌈Real.log t ^ 2⌉₊ : ℝ)
    nlinarith
  · exact div_pos (Real.rpow_pos_of_pos htlog₀ _) (Real.sqrt_pos.2 ht₀)
  · exact div_pos (Real.rpow_pos_of_pos hvlog₀ _) (Real.sqrt_pos.2 hv₀)
  · change Real.log v ^ P / √v ≤ 2 * (Real.log t ^ P / √t)
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.2 hv₀) (Real.sqrt_pos.2 ht₀)]
    calc
      _ ≤ Real.log t ^ P * (2 * √v) :=
        mul_le_mul hvpow hsqrt (Real.sqrt_nonneg _) (Real.rpow_nonneg htlog₀.le _)
      _ = _ := by ring
  · have hh := hB v ((le_max_right _ _).trans ((le_max_left _ _).trans (hH.trans hv)))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hvlog₀.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hv₀.le _), ← Real.sqrt_eq_rpow] at hh
    change 8 * (Real.log v ^ P / √v) ≤ 1
    have hh' := (div_le_iff₀ (Real.sqrt_pos.2 hv₀)).2 hh
    linarith

end SigmaModel.ExpCentreRows

namespace SigmaModel

open ExpCentreRows ExpCentreMean

theorem CentreRows.proof : CentreRows.Stmt := by
  intro n Cl hn hCl
  obtain ⟨D, hD, hcut⟩ := cutCoord_bound n
  obtain ⟨Kdist, hKd, hdist⟩ := TorusSiteDist.proof
  obtain ⟨_, L₀, P₀, hP⟩ := PrecisionAt.proof n Cl hn hCl
  let B : ℝ := 5 + 4 * (1 + Cl.B)
  have hB : 1 ≤ B := by dsimp [B]; linarith [hCl.B_pos]
  refine ⟨0, max L₀ 2, max P₀ 0, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, hP⟩ := hP L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hP⟩ := hP W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hP⟩ := hP Kc hKc
  have hKpos : 0 < K := by linarith
  obtain ⟨a₀, c, C, r₀, ha₀, _, hC, hwindow⟩ :=
    WindowBounds.proof K⁻¹ K K⁻¹ Kdist (by positivity) hKpos (by positivity) hKd
  let N : ℝ := (B * (262145 ^ 2 * C * B) + 1) * (96 * B + 40 * B * B + B * D * Kc)
  let Kbig : ℝ := max 32 (max (1000 * (5 * (L : ℝ) + 2)) (100000 * (max r₀ 0 + 1)))
  have hKc' : 1 ≤ Kc := hK₀.trans hKc
  have hN : 1 ≤ N := by
    dsimp [N]
    apply one_le_mul_of_one_le_of_one_le
    · have hnn : 0 ≤ B * (262145 ^ 2 * C * B) := by positivity
      linarith
    · nlinarith only [hB, show 0 ≤ B * B by positivity,
        show 0 ≤ B * D * Kc by positivity]
  refine ⟨N, hN, fun P hPP => ?_⟩
  obtain ⟨H₀, hP⟩ := hP P ((le_max_left _ _).trans hPP)
  obtain ⟨H₁, hLarge⟩ := local_scales hn ((le_max_right _ _).trans hL)
    ((le_max_right _ _).trans hPP) Kbig
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hdata => ?_⟩
  have hpr := hP H ((le_max_left _ _).trans hH) k hk X₀ hdata
  obtain ⟨hMl, hu₀, hw₀, hratio₀, hsmall₀⟩ :=
    hLarge H ((le_max_right _ _).trans hH) k hk
  intro 𝕜 _ G G' _ _ X r δ κ hX hR
  subst X₀
  have hMlarge : Kbig ≤ (X.M : ℝ) := by rw [hdata.scaleM.1]; exact hMl
  have hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M := by
    have hs : (X.g.side : ℝ) ≤ 5 * (L : ℝ) := by
      rcases hdata.side with h | h <;> rw [h] <;> push_cast <;>
        linarith [Nat.cast_nonneg (α := ℝ) L]
    calc
      _ ≤ 1000 * (5 * (L : ℝ) + 2) := by linarith
      _ ≤ Kbig := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ _ := hMlarge
  have hr₀ : r₀ ≤ X.range := range_lower X.toStepData
    ((le_max_right _ _).trans ((le_max_right _ _).trans hMlarge))
  have hu : 0 < X.u := by rw [hdata.scaleU.1]; exact hu₀
  have hw : 0 < X.u' := by rw [hdata.scaleU.2]; exact hw₀
  have hratio : X.u' ≤ 2 * X.u := by rw [hdata.scaleU.1, hdata.scaleU.2]; exact hratio₀
  have hsmall : 8 * X.u' ≤ 1 := by rw [hdata.scaleU.2]; exact hsmall₀
  obtain ⟨ε, κ₀, C₀, hgeom, hO, _⟩ := hdata.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hgeom]; rfl
  have hKern := kernelBudgets X hCl hO hc₀ hR.coarse
  have hKcX : 1 ≤ X.Kc := by rw [hdata.scaleK]; exact hKc'
  intro s o
  refine ⟨hu.le, fun _ hgood h hh ho => ?_⟩
  classical
  have hprec : IsWindowPrecision X.prec X.T.dist K⁻¹ K K⁻¹ X.range :=
    hpr G G' X.T X.T' hR.coarse
  have hwCov := ((hwindow G X.prec X.T.dist X.range (hdist G X.T) hr₀ hprec
    (X.free s.B s.m)).1 0 le_rfl).1
  have hcov (x : G) : ∑ y ∈ X.free s.B s.m, |X.covK s.B s.m x y| ≤ C := by
    have hb := absBudget_of_weighted (by positivity : 0 ≤ 2 * a₀)
      (fun i j => (hdist G X.T).nonneg i j) hwCov
    simpa [StepOn.covK] using sum_abs_le (X.free s.B s.m) _ (absBudget_row hb x)
  let T : ℝ := (96 * B + 40 * B * B + B * D * X.Kc) * X.u
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hnear := (at_to_place X hO.grid.lawful hR.coarse ho).mono
    (show (X.g.side : ℝ) + 1 ≤ X.M / 20 by linarith)
  have haff (m : ℕ) (hm : m ≤ 8) (A : Fin m → G' → Skew n)
      (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * ‖v‖) (j : RowOf G ⊕ G') (hj : j ∈ X.rows s.B s.m)
      (hjnear : PlaceWithin X.T (X.M / 20 : ℝ)
        (X.g.blockPlace (X.T'.lift o)) (affinePlace X j)) :
      BoundedJet (fun z => X.affine {s with V := rotateSpins A z s.V} j) T :=
    fromRotation (affine_bound X s A hB hKern hO.grid.lawful hR.coarse hM hu hw hratio
      hsmall hm hA hj hjnear hgood hO.grid (hc₀.symm ▸ hCl.c₀_lt.le) hKcX hD
      (fun y => by
        change RotationBound (fun z => fixedCoord X s A y z) (D * X.Kc * X.u)
        simpa [fixedCoord, StepOn.cutA, StepOn.turnSq, StepOn.coord, StepOn.parent, spin,
          mul_assoc] using hcut A s.V (X.T.blockOf X.g X.T' y) (s.q y)
            X.u X.u' X.Kc hu hw hratio hsmall hKcX hm (fun i => hA i _)))
  have hN_eq : N * X.big ^ (0 : ℕ) * X.u = (B * (262145 ^ 2 * C * B) + 1) * T := by
    rw [pow_zero, mul_one]
    dsimp [N, T]
    rw [hdata.scaleK]
    ring
  rw [hN_eq]
  constructor
  · apply BoundedJet.toJetAt (fun m A => (affine_smooth X s A hO.grid hR.coarse hh).contDiffAt)
    intro m hm A hA
    apply (haff m hm A hA h hh hnear).mono
    apply le_mul_of_one_le_left hT
    have hp : 0 ≤ B * (262145 ^ 2 * C * B) := by positivity
    linarith
  · apply BoundedJet.toJetAt (fun m A => (residual_smooth X s hO.grid hR.coarse hh A).contDiffAt)
    intro m hm A hA
    exact residual_jet X s hT hB hC.le hKern hO.grid hR.coarse hO.step.2.2.1 hM
      hw hsmall hh ho hm A hA hcov (haff m hm A hA)

theorem CentreBounds.proof : CentreBounds.Stmt :=
  centreBounds CentreMean.proof CentreRows.proof

end SigmaModel
