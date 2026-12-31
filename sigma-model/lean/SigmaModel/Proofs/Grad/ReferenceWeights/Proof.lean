module

public import SigmaModel.Proofs.Grad.ReferenceWeights.TraceComparison
public import SigmaModel.Proofs.Obs.Trace.Rows
public import SigmaModel.Proofs.Obs.Grid.GridInstances
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
public import SigmaModel.Proofs.Lift.BandFine.Plane

/-! GradReferenceWeights, P2:L3230–3247. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact Grad SigmaModel.Pred ObsFold ObsTrace
open scoped Matrix

noncomputable section

private theorem half_lambda {n : ℕ} {b c CL : ℝ} (hb : 0 < b)
    (hn : 3 ≤ n) (hc : 0 ≤ c) (hCL : c ≤ CL) (hlarge : 2*(n : ℝ)*CL ≤ b) :
    1/2 ≤ lambda n b c := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_le_mul (show (n : ℝ)-2 ≤ n by linarith) hCL hc (by positivity)
  unfold lambda
  have h' : ((n : ℝ)-2)*c/b ≤ 1/2 := by rw [div_le_iff₀ hb]; linarith
  linarith

private theorem fold_point_bound {R : ℕ} [NeZero R] {C : Lattice → Lattice → ℝ}
    {U : ℝ} (hC : KernelLe latticeDistance 0 C U U) (x y : Site R R) :
    |planeFold R C x y| ≤ U :=
  (Finset.single_le_sum (fun j _ => abs_nonneg (planeFold R C x j))
    (Finset.mem_univ y)).trans (fold_absolute_row le_rfl hC x)

private theorem weighted_free_trace (D₀ : TraceTower) (s : Schedule) (hs : s.Valid)
    (hL : s.L = D₀.L) {I : IncomingTower s hs true}
    {C : Fin s.J → Lattice → Lattice → ℝ} {b : ℤ → ℝ} {a D U V B₀ CL : ℝ}
    (ha : 0 < a) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V) (hB₀ : 1 ≤ B₀)
    (hsmall : D*(D/(s.L : ℝ)) ≤ 1/2)
    (hCL : (2*D^2+1)*U ≤ CL)
    (hCL' : 4*D*(Real.exp (2*a)*(2*D^2+1))*V*B₀*U + (2*D^2+1)*V ≤ CL)
    (hbudget : ∀ i : Fin s.J, 0 < b i.val ∧ 2*(s.n : ℝ)*CL ≤ b i.val)
    (hmono : ∀ i j : ℕ, j ≤ i → i ≤ s.J → b i ≤ B₀*b j)
    (hT : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP D₀.φ (C i)) a D (D/g.L))
    (hT₀ : ∀ i : Fin s.J, let g := s.grid hs true i
      Transport g (g.liftP D₀.φ (D₀.C i.val)) a D (D/g.L))
    (hpred : ∀ i : Fin s.J, ∀ x Y, (s.grid hs true i).liftP D₀.φ (D₀.C i.val) x Y =
      (D₀.grid i.val).pred (D₀.C i.val) x Y)
    (hcmp : FreeComparison s hs D₀.φ C (fun i => D₀.C i.val) b a U V)
    (hp : ∀ i : Fin s.J, let g := s.grid hs true i
      foldKernel (Periods.square g.fine g.fine).lift (Periods.square g.coarse g.coarse).proj
        (g.liftP D₀.φ (C i)) = g.P D₀.φ (I i).K)
    (hc : ∀ i : Fin s.J, planeFold (s.sideAt true i.val) (C i) =
      (s.grid hs true i).C D₀.φ (I i).K)
    (hpos : ∀ i : Fin s.J, ((s.grid hs true i).C D₀.φ (I i).K).PosDef)
    (i : Fin s.J) :
    let c := referenceTrace s hs D₀.φ I i
    let R := s.sideAt true 0
    let : NeZero R := s.levelNeZero hs true 0
    let c₀ := (∑ x : Site R R, torusPredVar D₀.grid D₀.C 0 i.val (Periods.square R R) x) /
      (R : ℝ)^2
    0 ≤ c ∧ c ≤ CL ∧ |c-c₀| ≤ CL/b i.val ∧ 1/2 ≤ lambda s.n (b i.val) c := by
  let : NeZero (s.sideAt true i.castSucc) := s.levelNeZero hs true i.castSucc
  have hf := actual_fold ha.le hD.le hsmall hT hp
  have hpw := actual_positive (hs := hs) (φ := D₀.φ) I i.castSucc
  have hcNonneg : 0 ≤ referenceTrace s hs D₀.φ I i :=
    trace_mean_nonneg hpw (hpos i).posSemidef
  have hrow (x : s.LevelSite true i.castSucc) :
      ∑ y, |referenceWeights s hs D₀.φ I i.castSucc x y| ≤ 2*D^2+1 := by
    rw [← hf i.castSucc]
    exact fold_absolute_row ha.le (weights_state ha.le hD.le hsmall hT i.castSucc).bound x
  have hcU := trace_mean_le (W := referenceWeights s hs D₀.φ I i.castSucc)
    (C := (s.grid hs true i).C D₀.φ (I i).K) hU.le hrow
    (fun x y => by rw [← hc i]; exact fold_point_bound (hcmp.covariance i) x y)
  have hcCL : referenceTrace s hs D₀.φ I i ≤ CL :=
    (le_abs_self _).trans (hcU.trans hCL)
  have hdiff := trace_stability ha.le hD.le hU.le hV.le hB₀ hsmall
    (fun j => (hbudget j).1) hmono hT hT₀ hcmp hf hc i
  have hfree := free_trace D₀ s hs hL a D (D/(s.L : ℝ)) ha.le
    (fun j => hT₀ j)
    (fun j => let w := weights_state ha.le hD.le hsmall hT₀ j
      ⟨AbsBound.of_weighted ha.le latticeDistance_nonneg w.bound, w.invariant⟩) hpred i
  dsimp only at hdiff hfree ⊢
  rw [hfree] at hdiff
  exact ⟨hcNonneg, hcCL, hdiff.trans (div_le_div_of_nonneg_right hCL' (hbudget i).1.le),
    half_lambda (hbudget i).1 hs.1 hcNonneg hcCL (hbudget i).2⟩

private theorem strip_abs {h : ℝ} (hh : 0 ≤ h) {f : Lattice → ℝ}
    (hs : Summable (fun x => |f x| *Real.exp (h*stepNorm x))) :
    Summable (fun x => |f x|) :=
  hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))

private theorem free_covariance_bound {C : Lattice → Lattice → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (h : KernelLe (fun x y => euclNorm (x-y)) a C M M) :
    KernelLe latticeDistance 0 C M M := by
  simpa only [Real.exp_zero, one_mul] using reweight (e := latticeDistance) (b := 0)
    (c := 0) h (fun x y => by
      simpa only [zero_mul, zero_add] using mul_nonneg ha (euclNorm_nonneg (x-y)))

end

end SigmaModel.GradReferenceWeights

namespace SigmaModel

open Compact Grad SigmaModel.Pred ObsFold ObsTrace GradReferenceWeights
open scoped Matrix

theorem GradReferenceWeights.proof : GradReferenceWeights.Stmt := by
  intro n hn φ hφ F a B h ha hB hh
  obtain ⟨A, Ng, hg⟩ := GridInstances.proof φ hφ
  obtain ⟨ap, BP, Np, hap, hBP, hp⟩ := Prediction.proof A F
  obtain ⟨ar, BR, Nr, har, hBR, _, hrowsFree⟩ := TraceRows.proof A F
  let t := min a (min h (ap/2))
  let BP' := max B (2*BP*Real.exp ap)
  have ht : 0 < t := lt_min ha (lt_min hh (by positivity))
  have hBP' : 0 < BP' := hB.trans_le (le_max_left _ _)
  obtain ⟨r, D, hr, hrt, hD, N, hN, hrows⟩ := CutPredictionRows.proof t BP' ht hBP'
  obtain ⟨E, hE, hstrip⟩ := uniform_reference_difference F h hh
  obtain ⟨K, hK⟩ := exists_nat_gt (2*D^2)
  let L₀ := max N (max K (max Ng (max Np Nr)))
  let M := 2*D^2+1
  refine ⟨r, M, hr, by dsimp [M]; positivity, L₀, by dsimp [L₀]; omega, ?_⟩
  intro L hL B₀ hB₀
  have hNL : N ≤ L := le_trans (le_max_left _ _) hL
  have hLg : Ng ≤ L := by dsimp [L₀] at hL; omega
  have hLp : Np ≤ L := by dsimp [L₀] at hL; omega
  have hLr : Nr ≤ L := by dsimp [L₀] at hL; omega
  have hlarge : 10 ≤ L := hN.trans hNL
  have hLpos : (0 : ℝ) < L := by positivity
  have hKL : (K : ℝ) ≤ L := by exact_mod_cast (show K ≤ L by dsimp [L₀] at hL; omega)
  have hsmall : D*(D/(L : ℝ)) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hLpos]
    nlinarith only [hK, hKL]
  have hreg := (hg L hLg).1
  obtain ⟨ac, MC, hac, hMC, hCov⟩ := Covariance.proof A F L
  obtain ⟨U,V,hU,hV,hcompare⟩ := covariance_prediction_bounds L (by omega) a B h r
    (E*B₀) (max MC D) hB hr (hrt.trans_le (min_le_left _ _))
    (hrt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)
    (hMC.trans_le (le_max_left _ _))
  let CL := M*U + (4*D*(Real.exp (2*r)*M)*V*B₀*U+M*V) + 1
  let H₀ := max 1 (2*(n : ℝ)*CL)
  have hCL : 0 < CL := by dsimp [CL, M]; positivity
  refine ⟨CL, H₀, hCL, le_max_left _ _, ?_⟩
  intro s hs hsn hsL hH b hb hmono I κ κ₀ C C₀ hTower _ hform hinput
  let G := fun i : Fin s.J => C i.val
  let G₀ := fun i : Fin s.J => C₀ i.val
  have hb' (i : Fin s.J) : 0 < b i.val :=
    lt_of_lt_of_le (by linarith [hs.2.2.2.2.1]) (hb i.val i.isLt.le)
  have hgs (i : Fin s.J) : (s.grid hs true i).L = L := hsL
  have hT (i : Fin s.J) : let g := s.grid hs true i
      Transport g (g.liftP φ (G i)) r D (D/g.L) := by
    let g := s.grid hs true i
    obtain ⟨hi, _, hshift⟩ := hinput i
    obtain ⟨hLegal, _, _, _, _, _, hPredBound, hMass, _, _, _⟩ := hi
    exact make_transport hLegal (schedule_remainder s hs i) (by rw [hgs]; exact hNL)
      (prediction_mono (min_le_left _ _) (le_max_left _ _) hB.le hPredBound)
      (by simpa only [← hgs i] using hshift) hMass hrows ht hBP'
  have hκ₀ (i : Fin s.J) : Summable (fun x => |κ₀ i.val x|) :=
    strip_abs hh.le (hinput i).2.1.2.1
  have hκ (i : Fin s.J) : Summable (fun x => |κ i.val x|) :=
    strip_abs hh.le (hinput i).2.1.2.2.1
  have hFree (i : Fin s.J) := CutEqualGrid.proof φ hφ (s.grid hs true i) (hT i).legal
    (by rw [hgs]; omega) (schedule_remainder s hs i)
  have hpeq (i : Fin s.J) : ∀ x Y, (s.grid hs true i).liftP φ (G₀ i) x Y =
      (ordinaryGrid φ L).pred (C₀ i.val) x Y := by
    rw [← hgs i]
    exact (hFree i).2.2.2.2 (κ₀ i.val) (C₀ i.val) (hκ₀ i)
      (by rw [hgs]; exact hTower.cov i.val) |>.2.2.1
  have hp₀ (i : ℕ) := hp (ordinaryGrid φ L) hreg hLp (κ₀ i) (C₀ i) (hform i) (hTower.cov i)
  have hT₀ (i : Fin s.J) : let g := s.grid hs true i
      Transport g (g.liftP φ (G₀ i)) r D (D/g.L) := by
    let g := s.grid hs true i
    have hOrd := (hFree i).2.2.2.2 (κ₀ i.val) (C₀ i.val) (hκ₀ i)
      (by rw [hgs]; exact hTower.cov i.val)
    have hPB := free_prediction_bound (hT i).legal (schedule_remainder s hs i) hap.le hBP.le
      hOrd.2.2.1 (by simpa only [hgs i, ordinaryGrid] using (hp₀ i.val).1)
    have hshift : ∀ x Y z, g.liftP φ (G₀ i) (x+g.L • z) (Y+z) = g.liftP φ (G₀ i) x Y := by
      intro x Y z
      rw [hpeq, hpeq, hgs, ← LiftBandFine.ordinary_mat φ L z]
      exact DriftHighPrediction.prediction_translate hreg (hκ₀ i) (hTower.cov i.val) x Y z
    exact make_transport (hT i).legal (schedule_remainder s hs i) (by rw [hgs]; exact hNL)
      (prediction_mono ((min_le_right _ _).trans (min_le_right _ _)) (le_max_right _ _)
        (by positivity) hPB) hshift (fun x => by
        change HasSum (fun Y => g.liftP φ (G₀ i) x Y) 1
        rw [show (fun Y => g.liftP φ (G₀ i) x Y) =
          (ordinaryGrid φ L).pred (C₀ i.val) x from funext (hpeq i x)]
        exact (hp₀ i.val).2.1 x)
      hrows ht hBP'
  have hCov₀ (i : ℕ) : KernelLe (fun x y => euclNorm (x-y)) ac (C₀ i) MC MC ∧
      ∀ x y, C₀ i x y = C₀ i y x := by
    obtain ⟨_, C', _, he, hk, hsym, _⟩ := hCov (ordinaryGrid φ L) hreg rfl (κ₀ i) (hform i)
    simpa only [← he (C₀ i) (hTower.cov i)] using And.intro hk hsym
  let D₀ : TraceTower :=
    { φ := φ, L := L, large := by omega, A := A, F := F, κ := κ₀, C := C₀
      regular := hreg, form := hform, tower := hTower
      a := min ar ac, B := BR, M := MC
      rate_pos := lt_min har hac, row_pos := hBR, cov_pos := hMC
      rows := fun k j x => LiftBandFine.star_rate (hrowsFree _ κ₀ C₀
        (fun i => ⟨hreg,hLr,hform i⟩) hTower k j x) (min_le_left _ _)
      mass := fun i => (hp₀ i).2.1
      cov := fun i => FormalContraction.kernel_rate_mono (hCov₀ i).1 (min_le_right _ _)
        (fun _ _ => euclNorm_nonneg _)
      symmetric := fun i => (hCov₀ i).2 }
  have hcmp : FreeComparison s hs φ G G₀ b r U V := by
    have hPlane (i : Fin s.J) := (hinput i).1
    have hresult (i : Fin s.J) := hcompare (s.grid hs true i) φ A (κ i) (κ₀ i) (G i) (G₀ i)
      (1/b i.val) (div_nonneg zero_le_one (hb' i).le) (hT i).legal (hgs i) (hT i).exactSide
      (by rw [hgs]; exact hreg) (hκ i) (hκ₀ i)
      (by obtain ⟨_, _, _, _, hInv, _⟩ := hPlane i; exact hInv)
      (by rw [hgs]; exact hTower.cov i.val)
      (by obtain ⟨_, _, _, _, _, hDecay, _⟩ := hPlane i; exact hDecay)
      (fun x y => by simpa only [mul_one_div] using hstrip (hb' i) (by linarith) (hinput i).2.1 x y)
      (ObsEnergy.kernel_mono (free_covariance_bound hac.le (hCov₀ i.val).1)
        (le_max_left _ _) (le_max_left _ _))
      (ObsEnergy.kernel_mono (hT₀ i).bound (le_max_right _ _) (by gcongr; exact le_max_right _ _))
    exact ⟨fun i => by simpa only [mul_one_div] using (hresult i).2.2,
      fun i => (hresult i).1, fun i => by simpa only [mul_one_div] using (hresult i).2.1,
      fun i => cov_abs (hTower.cov i.val)⟩
  have hS : D*(D/(s.L : ℝ)) ≤ 1/2 := by rwa [hsL]
  have hreadout (i : Fin s.J) : let g := s.grid hs true i
      planeFold g.fine (G i) = g.C φ (I i).K ∧ (g.C φ (I i).K).PosDef ∧
      foldKernel (Periods.square g.fine g.fine).lift (Periods.square g.coarse g.coarse).proj
        (g.liftP φ (G i)) = g.P φ (I i).K := by
    obtain ⟨_, _, _, _, _, _, _, _, hCovFold, hCovPos, hPredFold⟩ := (hinput i).1
    exact ⟨hCovFold, hCovPos, hPredFold⟩
  have hpF (i : Fin s.J) := (hreadout i).2.2
  have hfold := actual_fold hr.le hD.le hS hT hpF
  have hw := weights_state hr.le hD.le hS hT
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨hfold i, (hw i).invariant, (hw i).symmetric, fun x =>
      ⟨(hw i).mass x, by simpa only [Real.norm_eq_abs] using (hw i).bound.1 x⟩⟩
  · intro i
    let : NeZero (s.sideAt true i) := s.levelNeZero hs true i
    refine ⟨actual_positive I i, fun x => ?_⟩
    rw [← hfold i]
    exact folded_row hr.le (hw i).bound (hw i).mass x
  · intro i
    apply weighted_free_trace D₀ s hs hsL hr hD hU hV hB₀ hS ?_ ?_ ?_ hmono hT hT₀ hpeq
      hcmp hpF (fun j => (hreadout j).1) (fun j => (hreadout j).2.1) i
    · change M*U ≤ CL
      dsimp only [CL]
      have hM : 0 ≤ M := by dsimp [M]; positivity
      linarith only [show 0 ≤ 4*D*(Real.exp (2*r)*M)*V*B₀*U+M*V by positivity]
    · change 4*D*(Real.exp (2*r)*M)*V*B₀*U+M*V ≤ CL
      dsimp only [CL]
      have hM : 0 ≤ M := by dsimp [M]; positivity
      linarith only [mul_nonneg hM hU.le]
    · intro j
      exact ⟨hb' j, by
        rw [hsn]
        exact (le_max_right 1 _).trans (hH.trans (hb j.val j.isLt.le))⟩

end SigmaModel
