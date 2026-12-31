module

public import SigmaModel.Statements.Del.RefinementPieces
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Assembly of u.del.refineCompact and u.del.sampleJoin (P2:L4400–4519)
-/

@[expose] public section

namespace SigmaModel

open Compact Stiff Del MeasureTheory
open scoped ContDiff

/-- A mollifier of the required kind exists. -/
theorem delMollifierExists : ∃ ρ : E2 → ℝ, SmoothMollifier ρ := by
  let b : ContDiffBump (0 : E2) := ⟨1/2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, fun x => b.nonneg_normed x, ?_,
    b.integral_normed⟩
  intro x hx
  have h : x ∉ Function.support (b.normed volume) := by
    rw [b.support_normed_eq]
    simpa [b] using hx
  simpa using h

/-- Mollifications of two fields agree where the fields agree on a unit neighbourhood. -/
theorem delMollifiedCongr {ρ : E2 → ℝ} (hρ : SmoothMollifier ρ) {g lstar rad : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) {u v : JoinContField}
    (huv : Set.EqOn u v (joinContRegion (rad+1) \ joinContDisk lstar))
    {z : E2} (hz : z ∈ joinContRegion rad) (hz' : z ∉ joinContDisk (lstar+1)) :
    mollifiedField ρ g u z = mollifiedField ρ g v z := by
  have h : (∫ x, ρ x • u (z-g • x)) = ∫ x, ρ x • v (z-g • x) := by
    congr 1
    funext x
    by_cases hx : 1 ≤ ‖x‖
    · simp [hρ.2.2.1 x hx]
    have hgx : ‖g • x‖ ≤ g := by
      rw [norm_smul, Real.norm_of_nonneg hg.le]
      exact mul_le_of_le_one_right hg.le (le_of_not_ge hx)
    simp only [joinContRegion, joinContDisk, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right, not_le] at hz hz'
    have hmem : z-g • x ∈ joinContRegion (rad+1) \ joinContDisk lstar := by
      refine ⟨?_, ?_⟩
      · simp only [joinContRegion, Metric.mem_ball, dist_zero_right]
        linarith [norm_sub_le z (g • x)]
      · simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith [norm_sub_norm_le z (g • x)]
    rw [huv hmem]
  unfold mollifiedField
  rw [h]

/-- A field which agrees with W on the buffered region and with U off the disk,
when U and W agree there outside the disk. -/
theorem delGlueFields {rad lstar B G : ℝ} {U W : JoinContField}
    (heq : ∀ z ∈ joinContRegion rad, z ∉ joinContDisk (lstar+1) → U z = W z)
    (hR : JoinContRegular rad W) (hD : JoinContDensityBound rad G W)
    (hB : DerivativeBound rad B W) :
    ∃ V : JoinContField, Set.EqOn V W (joinContRegion rad) ∧ JoinContRegular rad V ∧
      JoinContDensityBound rad G V ∧ DerivativeBound rad B V ∧
      Set.EqOn U V (joinContDisk (lstar+1))ᶜ ∧
      (∀ w : JoinContField, gradDistanceSq (rad+1) w V = gradDistanceSq (rad+1) w W) ∧
      ∀ z ∈ joinContDisk (rad+1), V z = W z := by
  classical
  let V : JoinContField := (joinContDisk (lstar+1)).piecewise W U
  have hVW : Set.EqOn V W (joinContRegion rad) := by
    intro z hz
    by_cases hz' : z ∈ joinContDisk (lstar+1)
    · exact Set.piecewise_eq_of_mem _ _ _ hz'
    · exact (Set.piecewise_eq_of_notMem _ _ _ hz').trans (heq z hz hz')
  have hopen : IsOpen (joinContRegion rad) := Metric.isOpen_ball
  have hd : Set.EqOn (fderiv ℝ V) (fderiv ℝ W) (joinContRegion rad) := fun z hz =>
    Filter.EventuallyEq.fderiv_eq (hVW.eventuallyEq_of_mem (hopen.mem_nhds hz))
  have hsub : joinContDisk (rad+1) ⊆ joinContRegion rad :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨V, hVW, ⟨hR.1.congr hVW, fun x hx => ?_⟩, fun z hz => ?_,
    ⟨fun x hx => ?_, fun x hx y hy => ?_⟩,
    fun z hz => (Set.piecewise_eq_of_notMem _ _ _ hz).symm, fun w => ?_,
    fun z hz => hVW (hsub hz)⟩
  · rw [hVW hx]
    exact hR.2 x hx
  · have hball : Metric.closedBall z 1 ⊆ joinContRegion rad := by
      intro y hy
      simp only [joinContDisk, joinContRegion, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right] at hz hy ⊢
      linarith [norm_le_norm_add_norm_sub' y z, dist_eq_norm y z]
    have he : joinContEnergy V (Metric.closedBall z 1) =
        joinContEnergy W (Metric.closedBall z 1) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
      simp only [insertionEnergyDensity, hd (hball hy)]
    exact he.trans_le (hD z hz)
  · rw [hd hx]
    exact hB.1 x hx
  · rw [hd hx, hd hy]
    exact hB.2 x hx y hy
  · refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
    have hz' := hd (hsub hz)
    simp only [sub_apply, hz']

theorem delRefinementMollification_of (est : DelRefinementEstimates.Stmt)
    (mol : DelSampleMollification.Stmt) : DelRefinementMollification.Stmt := by
  intro L r hr a η C₀ t₀ C_radius b₁ ha hη hη' hC₀ ht₀ hCr hb ρ hρ
  have hL : 10 ≤ L := hr.2.1
  obtain ⟨lstar, G, hl, hG, hrad, est⟩ :=
    est L r hr a η C₀ t₀ C_radius b₁ ha hη hη' hC₀ ht₀ hCr hb
  obtain ⟨G', hG', mol⟩ := mol L hL ρ hρ G hG
  refine ⟨lstar, G', hl, hG', hrad, fun rad hr2 => ?_⟩
  obtain ⟨CE, jE, hCE, hjE, est⟩ := est rad hr2
  obtain ⟨C', jM, hC', _, mol⟩ := mol rad (by linarith) CE hCE
  refine ⟨max CE (2*C'), max jE jM, lt_max_of_lt_left hCE, hjE.trans (le_max_left _ _), ?_⟩
  intro j hj
  obtain ⟨B, hB, mol⟩ := mol j ((le_max_right _ _).trans hj)
  refine ⟨B, hB, fun k hk => ?_⟩
  obtain ⟨window, H₀, hw, hH₀, est⟩ := est j ((le_max_left _ _).trans hj) k hk
  refine ⟨window, H₀, hw, hH₀, fun H hH => ?_⟩
  obtain ⟨β₀, hβ₀, est⟩ := est H hH
  refine ⟨β₀, hβ₀, ?_⟩
  intro β R hβ hR hs D hD i hi o u v huv fine mid h g
  have := (r.schedule H β R).levelNeZero hs false fine
  have := (r.schedule H β R).levelNeZero hs false mid
  have E := est β R hβ hR hs D hD i hi o u v huv
  obtain ⟨hag, hsf, hsm, hcu, hcv, hmu, hmv, hdu, hdv, hSu, hSv, heq, hGu, hGv, hsup⟩ := E
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hg : 0 < g := zpow_pos (by linarith) _
  have hg1 : g ≤ 1 := zpow_le_one_of_nonpos₀ hLr (by simp)
  have hh : 0 < h := zpow_pos (by linarith) _
  have mu := mol ((r.schedule H β R).sideAt false mid) hsm (o mid) (u mid) hmu hdu hSu
  have mv := mol ((r.schedule H β R).sideAt false mid) hsm (o mid) (v mid) hmv hdv hSv
  obtain ⟨hRu, hDu, hBu, hcu'⟩ := mu
  obtain ⟨hRv, hDv, hBv, hcv'⟩ := mv
  have cu := hcu' ((r.schedule H β R).sideAt false fine) h (o fine) (u fine) hh hGu
    (fun z hz => (hsup z hz).1)
  have cv := hcv' ((r.schedule H β R).sideAt false fine) h (o fine) (v fine) hh hGv
    (fun z hz => (hsup z hz).2)
  have hCR : CE ≤ max CE (2*C') := le_max_left _ _
  have h2C : C' ≤ max CE (2*C') := le_trans (by linarith) (le_max_right _ _)
  have hhp : (0 : ℝ) ≤ h^(9/10 : ℝ) := Real.rpow_nonneg hh.le _
  have hg3 : (0 : ℝ) ≤ g^(3/10 : ℝ) := Real.rpow_nonneg hg.le _
  have hg9 : (0 : ℝ) ≤ g^(9/10 : ℝ) := Real.rpow_nonneg hg.le _
  refine ⟨hag, hsf, fun e he => (hcu e he).trans (mul_le_mul_of_nonneg_right hCR hhp),
    fun e he => (hcv e he).trans (mul_le_mul_of_nonneg_right hCR hhp), ?_⟩
  obtain ⟨V, hVW, hRV, hDV, hBV, hUV, hgrad, hval⟩ := delGlueFields
    (U := mollifiedField ρ g (affineField g (o mid) (u mid)))
    (fun z hz hz' => delMollifiedCongr hρ hg hg1 heq hz hz') hRv hDv hBv
  refine ⟨_, V, fun _ _ => rfl, hVW, hRu, hRV, hDu, hDV, hBu, hBV, hUV,
    cu.1.trans (mul_le_mul_of_nonneg_right h2C hg3),
    (hgrad _).trans_le (cv.1.trans (mul_le_mul_of_nonneg_right h2C hg3)), fun z hz => ?_⟩
  rw [hval z hz]
  refine (add_le_add (cu.2 z hz) (cv.2 z hz)).trans ?_
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hg9

theorem delRefinedPaths_of (mol : DelRefinementMollification.Stmt)
    (join : DelSampleJoin.Stmt) : DelRefinedPaths.Stmt := by
  intro L r hr a η C₀ t₀ C_radius b₁ ha hη hη' hC₀ ht₀ hCr hb ψ hψ frame hf
  obtain ⟨ρ, hρ⟩ := delMollifierExists
  obtain ⟨lstar, G, hl, hG, _, mol⟩ :=
    mol L r hr a η C₀ t₀ C_radius b₁ ha hη hη' hC₀ ht₀ hCr hb ρ hρ
  obtain ⟨Dmin, hDmin, join⟩ :=
    join L r hr a ha ψ hψ frame hf (η/2000) lstar G (by positivity) hl hG
  refine ⟨Dmin, hDmin, fun ratio hra => ?_⟩
  obtain ⟨smin, hsmin, join⟩ := join ratio hra
  refine ⟨smin, hsmin, fun scale hsc => ?_⟩
  obtain ⟨rad, hrad, join⟩ := join scale hsc
  obtain ⟨C_R, jm, hCR, _, mol⟩ := mol rad hrad
  obtain ⟨jJ, _, join⟩ := join C_R hCR
  let j := max jm jJ
  obtain ⟨B, hB, mol⟩ := mol j (le_max_left _ _)
  obtain ⟨length, kJ, hlen, hkJ, join⟩ := join j (le_max_right _ _) B hB
  refine ⟨rad, length, max j kJ, by linarith, hlen, hkJ.trans (le_max_right _ _),
    fun k hk => ?_⟩
  obtain ⟨window, HM, hw, _, mol⟩ := mol k ((le_max_left _ _).trans hk)
  obtain ⟨N, δ, HJ, hδ, hHJ, join⟩ := join k ((le_max_right _ _).trans hk)
  refine ⟨N, δ, window, max HM HJ, hδ, hw, hHJ.trans (le_max_right _ _), fun H hH => ?_⟩
  obtain ⟨βM, hβM, mol⟩ := mol H ((le_max_left _ _).trans hH)
  obtain ⟨βJ, _, join⟩ := join H ((le_max_right _ _).trans hH)
  refine ⟨max βM βJ, hβM.trans (le_max_left _ _), ?_⟩
  intro β R hβ hR hs D hD i hi o u v huv fine P faces
  have hjk : j ≤ k := (le_max_left _ _).trans hk
  have M := mol β R ((le_max_left _ _).trans hβ) hR hs D hD i hi o u v huv
  obtain ⟨hag, hside, hcu, hcv, U, V, _, _, hRu, hRv, hDu, hDv, hBu, hBv, heq, hGu, hGv,
    hsup⟩ := M
  have hcut := huv.2.1 fine (le_refl _) (Nat.sub_le _ _)
  exact join β R ((le_max_right _ _).trans hβ) hR hs D hD fine (o fine) (u fine) (v fine)
    hcut.1 hcut.2 hag hside hcu hcv U V hRu hRv hDu hDv hBu hBv heq hGu hGv hsup

end SigmaModel
