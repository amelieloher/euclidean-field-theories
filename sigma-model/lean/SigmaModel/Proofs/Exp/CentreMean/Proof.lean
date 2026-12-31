module

public import SigmaModel.Proofs.Exp.CentreMean.Affine
import SigmaModel.Proofs.Obs.Window.Bounds
import SigmaModel.Proofs.Exp.Precision.Precision
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum.RealSqrt
import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-! The Gaussian centre, CentreMean (L1328, L1341–L1344, L1361). -/

public section

namespace SigmaModel.ExpCentreMean

open ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem sum_row_subtype {B : ℝ} (hB : KernelBudgets X B) (y : G) :
    ∑ h : X.rows s.B s.m, |X.rowK h y| ≤ B := by
  rw [sum_subtype_abs (X.rows s.B s.m) (fun h => X.rowK h y)]
  exact hB.col y _

private theorem mean_smooth {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') {x : G} (hx : x ∈ X.free s.B s.m)
    {m : ℕ} (A : Fin m → G' → Skew n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.mu {s with V := rotateSpins A z s.V} x) := by
  classical
  simp only [StepOn.mu, hx, dite_true, tangentMean, StepOn.matD, StepOn.matC]
  apply ContDiff.neg
  apply tang_smooth (rotatedSpin_smooth A s.V _)
  apply ContDiff.sum (s := (Finset.univ : Finset (X.free s.B s.m)))
  intro y _
  apply ContDiff.const_smul
  apply tang_smooth (rotatedSpin_smooth A s.V _)
  apply ContDiff.sum (s := (Finset.univ : Finset (X.rows s.B s.m)))
  intro h _
  exact (affine_smooth X s A hg hc h.property).const_smul (X.rowK h y)

private theorem weighted_mean_bound {B C D : ℝ} (hB : 1 ≤ B) (hK : KernelBudgets X B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hw : 0 < X.u') (hw' : 8 * X.u' ≤ 1)
    {x : G} (hx : x ∈ X.free s.B s.m) {o : G'}
    (ho : X.T.blockOf X.g X.T' x = o)
    {m : ℕ} (hm : m ≤ 8) (A : Fin m → G' → Skew n)
    (hA : ∀ i x v,
      ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (hCov : ∑ y ∈ X.free s.B s.m, |X.covK s.B s.m x y| ≤ C)
    (hAffine : ∀ h ∈ X.rows s.B s.m,
      PlaceWithin X.T (X.M / 20 : ℝ)
        (X.g.blockPlace (X.T'.lift o)) (affinePlace X h) →
      RotationBound (fun z => X.affine {s with V := rotateSpins A z s.V} h) D)
    (havg : X.O.avg = X.g.avg) :
    RotationBound (fun z => X.mu {s with V := rotateSpins A z s.V} x)
      (262145 ^ 2 * C * B * D) := by
  classical
  let E := X.free s.B s.m
  let R := X.rows s.B s.m
  let f (h : R) (z : Fin m → ℝ) := X.affine {s with V := rotateSpins A z s.V} h
  let t (y : E) (z : Fin m → ℝ) := ∑ h : R, X.rowK h y • f h z
  let p (y : G) (z : Fin m → ℝ) : Amb n :=
    rotateSpins A z s.V (X.T.blockOf X.g X.T' y)
  have hp (y : G) : RotationBound (p y) 2 :=
    rotatedSpin_bound A s.V _ hw hw' hm (fun i => hA i _)
  have ht (y : E) : ContDiff ℝ (⊤ : ℕ∞) (t y) :=
    ContDiff.sum fun h _ => (affine_smooth X s A hg hc h.property).const_smul _
  have hb (y : E) (hy : X.covK s.B s.m x y ≠ 0) : RotationBound (t y) (B * D) := by
    apply RotationBound.weighted Finset.univ _ _ hD
    · intro h _
      exact affine_smooth X s A hg hc h.property
    · intro h _ hD'
      exact hAffine h h.property (row_near_centre X s hg.lawful hc havg hM ho hy hD')
    · exact sum_row_subtype X s hK y
  have hsum : RotationBound (fun z => ∑ y : E, X.covK s.B s.m x y •
      tang (p y z) (t y z)) (C * (262145 * (B * D))) := by
    apply RotationBound.weighted Finset.univ _ _ (by positivity)
    · intro y _
      exact tang_smooth (hp y).1 (ht y)
    · intro y _ hy
      exact (hp y).tang (hb y hy) (by positivity)
    · simpa only [sum_subtype_abs] using hCov
  have h := (hp x).tang hsum (by positivity)
  have h' := h.scale (-1)
  simp only [StepOn.mu, hx, dite_true, tangentMean, StepOn.matD, StepOn.matC]
  convert h'.le (show |(-1 : ℝ)| * (262145 * (C * (262145 * (B * D)))) ≤
      262145 ^ 2 * C * B * D by rw [abs_neg, abs_one]; ring_nf; exact le_rfl) using 1
  funext z
  simp [p, t, f, StepOn.parent, E, R]

private theorem jetAt_of_rotation_bound {I : Type} {f : Config I n → Amb n} {V : Config I n}
    {u a : ℝ} (hs : ∀ m (A : Fin m → I → Skew n),
      ContDiff ℝ (⊤ : ℕ∞) (fun z => f (rotateSpins A z V)))
    (hb : ∀ m ≤ 8, ∀ A : Fin m → I → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
      RotationBound (fun z => f (rotateSpins A z V)) a) :
    JetAt 8 u f V a := by
  refine ⟨fun m A => ((hs m A).of_le (by simp)).contDiffAt, fun m hm A hA => ?_⟩
  have h := (hb m hm A hA).2 m hm
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · simp [Pi.norm_single]
  · simpa using h

private theorem mean_jet {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg) (hc₀ : X.S.c₀ ≤ 1)
    {B C D : ℝ} (hB : 1 ≤ B) (hK : KernelBudgets X B) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hu : 0 < X.u) (hw : 0 < X.u') (hwU : X.u' ≤ 2 * X.u) (hw' : 8 * X.u' ≤ 1)
    (hKc : 1 ≤ X.Kc)
    (hcut : ∀ {I : Type} {m : ℕ} (A : Fin m → I → Skew n) (V : Config I n)
      (x : I) (q : Sph n) (u w Kc : ℝ), 0 < u → 0 < w → w ≤ 2 * u → 8 * w ≤ 1 →
      1 ≤ Kc → m ≤ 8 →
      (∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
      RotationBound (fun z =>
        let e := rotateSpins A z V x
        Bg.descendingCutoff ((Kc * u) ^ 2) ((2 * (Kc * u)) ^ 2) (‖(q : Amb n) - e‖ ^ 2) •
          tang (e : Amb n) q) (D * Kc * u))
    {x : G} (hx : x ∈ X.free s.B s.m) {o : G'}
    (ho : X.T.blockOf X.g X.T' x = o)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hCov : ∑ y ∈ X.free s.B s.m, |X.covK s.B s.m x y| ≤ C) :
    JetAt 8 X.u' (fun V => X.mu {s with V := V} x) s.V
      ((262145 ^ 2 * C * B * (96 * B + 40 * B * B + B * D * X.Kc)) * X.u) := by
  apply jetAt_of_rotation_bound (fun m A => mean_smooth X s hg hc hx A)
  intro m hm A hA
  have h := weighted_mean_bound X s hB hK hC
    (show 0 ≤ (96 * B + 40 * B * B + B * D * X.Kc) * X.u by positivity)
    hg hc hM hw hw' hx ho hm A hA hCov
    (fun h hh hnear => affine_bound X s A hB hK hg.lawful hc hM hu hw hwU hw' hm hA
      hh hnear hgood hg hc₀ hKc hD
      (fun y => by
        have hb := hcut A s.V (X.T.blockOf X.g X.T' y) (s.q y) X.u X.u' X.Kc hu hw hwU
          hw' hKc hm (fun i => hA i _)
        convert hb using 1
        funext z
        simp [fixedCoord, StepOn.cutA, StepOn.turnSq, StepOn.coord, StepOn.parent, spin,
          mul_assoc])) havg
  exact h.le (by ring_nf; exact le_rfl)

private theorem range_lower (X : StepData) {r₀ : ℝ}
    (h : 100000 * (max r₀ 0 + 1) ≤ X.M) : r₀ ≤ X.range := by
  have hm := Nat.mod_lt X.M (by decide : 0 < 10 ^ 5)
  have he := Nat.mod_add_div X.M (10 ^ 5)
  have he' : (X.M % (10 ^ 5) : ℕ) + 100000 * X.range = X.M := he
  have hmod : (X.M % (10 ^ 5) : ℕ) < 100000 := hm
  have hmod' : ((X.M % (10 ^ 5) : ℕ) : ℝ) < 100000 := by exact_mod_cast hmod
  have he'' : ((X.M % (10 ^ 5) : ℕ) : ℝ) + 100000 * (X.range : ℝ) = X.M := by
    exact_mod_cast he'
  linarith [le_max_left r₀ 0]

private theorem scales {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (P R : ℝ)
    (hP : 0 ≤ P) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ k : ℕ, 1 ≤ k →
      R ≤ (stepM n L H k : ℝ) ∧ 0 < stepU n L H P k ∧
      0 < stepU n L H P (k - 1) ∧
      stepU n L H P (k - 1) ≤ 2 * stepU n L H P k ∧
      8 * stepU n L H P (k - 1) ≤ 1 := by
  obtain ⟨H₁, h₁⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max R 1))
  obtain ⟨H₂, h₂⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 8))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hγ : 0 ≤ stiffGamma n L :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  refine ⟨max (max 2 (stiffGamma n L)) (max H₁ H₂), fun H hH k hk => ?_⟩
  have hHγ : stiffGamma n L ≤ H := (le_max_right _ _).trans ((le_max_left _ _).trans hH)
  have hH₂ : 2 ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans hH)
  let t := stepH n L H k
  let t' := stepH n L H (k - 1)
  have ht : H ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : H ≤ t' := le_add_of_nonneg_right (by positivity)
  have htpos : 0 < t := by linarith
  have ht'pos : 0 < t' := by linarith
  have hlog (j : ℕ) : max R 1 ≤ Real.log (stepH n L H j) := h₁ _
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      (hH.trans (le_add_of_nonneg_right (by positivity)))))
  have hl : 1 ≤ Real.log t := (le_max_right _ _).trans (hlog k)
  have hl' : 1 ≤ Real.log t' := (le_max_right _ _).trans (hlog (k - 1))
  have ht_eq : t = t' + stiffGamma n L := by
    unfold t t' stepH
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have htt' : t' ≤ t := by linarith
  have htt : t ≤ 2 * t' := by linarith
  have hpow : Real.log t' ^ P ≤ Real.log t ^ P :=
    Real.rpow_le_rpow (by linarith) (Real.log_le_log ht'pos htt') hP
  have hsqrt : √t ≤ 2 * √t' := by
    have he := Real.sqrt_le_sqrt (show t ≤ 4 * t' by linarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at he
    norm_num at he
    exact he
  have hu : 0 < stepU n L H P k :=
    div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.2 htpos)
  have hu' : 0 < stepU n L H P (k - 1) :=
    div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.2 ht'pos)
  refine ⟨?_, hu, hu', ?_, ?_⟩
  · have h := Nat.le_ceil (Real.log t ^ 2)
    change R ≤ (⌈Real.log t ^ 2⌉₊ : ℝ)
    have hR := (le_max_left _ _).trans (hlog k)
    nlinarith only [h, hR, hl]
  · change Real.log t' ^ P / √t' ≤ 2 * (Real.log t ^ P / √t)
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.2 ht'pos) (Real.sqrt_pos.2 htpos)]
    calc
      _ ≤ Real.log t ^ P * (2 * √t') :=
        mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
      _ = _ := by ring
  · have hh := h₂ t' ((le_max_right _ _).trans ((le_max_right _ _).trans (hH.trans ht')))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht'pos.le _), ← Real.sqrt_eq_rpow] at hh
    have hle : stepU n L H P (k - 1) ≤ 1 / 8 :=
      (div_le_iff₀ (Real.sqrt_pos.2 ht'pos)).2 hh
    linarith

end SigmaModel.ExpCentreMean

namespace SigmaModel

open ExpCentreMean

theorem CentreMean.proof : CentreMean.Stmt := by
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
  let N : ℝ := 1 + 262145 ^ 2 * C * B * (96 * B + 40 * B * B + B * D * Kc)
  let Kbig : ℝ := max 32 (max (1000 * (5 * (L : ℝ) + 2)) (100000 * (max r₀ 0 + 1)))
  have hKc' : 1 ≤ Kc := hK₀.trans hKc
  have hN : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  refine ⟨N, hN, fun P hPP => ?_⟩
  obtain ⟨H₀, hP⟩ := hP P ((le_max_left _ _).trans hPP)
  obtain ⟨H₁, hS⟩ := scales hn ((le_max_right _ _).trans hL) P Kbig
    ((le_max_right _ _).trans hPP)
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hdata => ?_⟩
  have hpr := hP H ((le_max_left _ _).trans hH) k hk X₀ hdata
  obtain ⟨hM₀, hu₀, hw₀, hratio₀, hsmall₀⟩ := hS H ((le_max_right _ _).trans hH) k hk
  intro 𝕜 _ G G' _ _ X r δ κ hX hR
  subst X₀
  have hMlarge : Kbig ≤ (X.M : ℝ) := by rw [hdata.scaleM.1]; exact hM₀
  have hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M := by
    have hs : (X.g.side : ℝ) ≤ 5 * (L : ℝ) := by
      rcases hdata.side with h | h <;> rw [h] <;> push_cast
      all_goals linarith [Nat.cast_nonneg (α := ℝ) L]
    calc
      _ ≤ 1000 * (5 * (L : ℝ) + 2) := by linarith
      _ ≤ Kbig := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ _ := hMlarge
  have hr₀ : r₀ ≤ X.range := range_lower X.toStepData
    ((le_max_right _ _).trans ((le_max_right _ _).trans hMlarge))
  have hsmall : 8 * X.u' ≤ 1 := by rw [hdata.scaleU.2]; exact hsmall₀
  have hu : 0 < X.u := by rw [hdata.scaleU.1]; exact hu₀
  have hw : 0 < X.u' := by rw [hdata.scaleU.2]; exact hw₀
  have hratio : X.u' ≤ 2 * X.u := by rw [hdata.scaleU.1, hdata.scaleU.2]; exact hratio₀
  obtain ⟨ε, κ₀, C₀, hgeom, hO, _⟩ := hdata.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hgeom]; rfl
  have hKern := kernelBudgets X hCl hO hc₀ hR.coarse
  have hKcX : 1 ≤ X.Kc := by rw [hdata.scaleK]; exact hKc'
  intro s o
  refine ⟨hu.le, fun _ hgood x hx ho => ?_⟩
  classical
  have hprec : IsWindowPrecision X.prec X.T.dist K⁻¹ K K⁻¹ X.range :=
    hpr G G' X.T X.T' hR.coarse
  have hwCov := ((hwindow G X.prec X.T.dist X.range (hdist G X.T) hr₀ hprec
    (X.free s.B s.m)).1 0 le_rfl).1
  have hcov : ∑ y ∈ X.free s.B s.m, |X.covK s.B s.m x y| ≤ C := by
    have hb := absBudget_of_weighted (by positivity : 0 ≤ 2 * a₀)
      (fun i j => (hdist G X.T).nonneg i j) hwCov
    simpa [StepOn.covK] using sum_abs_le (X.free s.B s.m) _ (absBudget_row hb x)
  have hj := mean_jet X s hO.grid hR.coarse hO.step.2.2.1 (hc₀.symm ▸ hCl.c₀_lt.le)
    hB hKern hC.le hD hM hu hw hratio hsmall hKcX hcut hx ho hgood hcov
  refine ⟨hj.1, fun m hm A hA => (hj.2 m hm A hA).trans ?_⟩
  rw [pow_zero, mul_one, hdata.scaleK]
  dsimp [N]
  nlinarith only [hu.le]

end SigmaModel
