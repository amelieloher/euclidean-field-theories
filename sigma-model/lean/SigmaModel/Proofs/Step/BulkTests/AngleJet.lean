module

public import SigmaModel.Proofs.Drift.FiniteSide.Rotations

/-! # Affine angle tests of the rotation jets (L1074–L1078, L2116–L2120).

A direction bounded by the distance weight in `Periods.JetLe` gives a second
derivative at alignment with the two powers of the threshold removed.
-/

public section

namespace SigmaModel.RawBulkTests

open ObsJets DriftFiniteSide
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]

private theorem scaled_frame_bound {e v : Amb n} (h : IsFrame e v)
    (a B : ℝ) (ha : |a| ≤ B) (p : Amb n) :
    ‖Matrix.toEuclideanLin
      ((a • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1 : Skew n) :
        Matrix (Fin n) (Fin n) ℝ) p‖ ≤ B * ‖p‖ := by
  rw [← matrixEnd_apply, Submodule.coe_smul_of_tower, map_smul, smul_apply,
    matrixEnd_matrixOfSkew, norm_smul, Real.norm_eq_abs]
  have hp := (Bg.spinGenerator e v).le_opNorm p
  rw [(frame_generator h).2.2.2, one_mul] at hp
  exact (mul_le_mul_of_nonneg_left hp (abs_nonneg a)).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg p))

omit [AddCommGroup G] in
/-- Smoothness of a line of angles follows from the one-parameter rotation test. -/
theorem angleLine_contDiffAt {r : ℕ} {f : Config G n → 𝕜}
    {e v : Amb n} (h : IsFrame e v) (d : G → ℝ)
    (hs : ∀ A : Fin 1 → G → Skew n,
      ContDiffAt ℝ r (fun z => f (rotateSpins A z fun _ => tilt h 0)) 0) :
    ContDiffAt ℝ r (fun t : ℝ => f fun x => tilt h (t * d x)) 0 := by
  let A : Fin 1 → G → Skew n :=
    fun _ x => d x • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1
  have hline : ContDiffAt ℝ r (fun t : ℝ => (fun _ : Fin 1 => t)) 0 :=
    (contDiff_pi.mpr fun _ => contDiff_id).contDiffAt
  have hc := (hs A).comp (0 : ℝ) hline
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, A, rotateSpins_angles h, Finset.univ_unique,
    Finset.sum_singleton]

private theorem second_angle_pullback {g : ℝ → 𝕜} (hg : ContDiffAt ℝ 2 g 0)
    (u : ℝ) :
    iteratedFDeriv ℝ 2 (fun z : Fin 2 → ℝ => g (∑ j, z j * u)) 0
        (fun j => Pi.single j 1) = u ^ 2 • iteratedDeriv 2 g 0 := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    u • ∑ j : Fin 2, ContinuousLinearMap.proj j
  have hL (z : Fin 2 → ℝ) : L z = ∑ j, z j * u := by
    simp [L, mul_comm]
  have hfun : (fun z : Fin 2 → ℝ => g (∑ j, z j * u)) = g ∘ L := by
    funext z
    rw [Function.comp_apply, hL]
  obtain ⟨s, hsn, hgs⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨w, hws, hw, h0⟩ := mem_nhds_iff.mp hsn
  have hp : IsOpen (L ⁻¹' w) := hw.preimage L.continuous
  have h0L : (0 : Fin 2 → ℝ) ∈ L ⁻¹' w := by simpa using h0
  have hc := L.iteratedFDerivWithin_comp_right (hgs.mono hws) hw.uniqueDiffOn
    hp.uniqueDiffOn h0L (i := 2) (by norm_num)
  rw [iteratedFDerivWithin_of_isOpen 2 hp h0L,
    iteratedFDerivWithin_of_isOpen 2 hw h0L, map_zero] at hc
  rw [hfun, hc, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have he (j : Fin 2) : L (Pi.single j 1) = u := by
    rw [hL]
    simp only [← Finset.sum_mul, Finset.sum_pi_single', Finset.mem_univ, ite_true, one_mul]
  simp only [he, iteratedDeriv_eq_iteratedFDeriv]
  have hs := (iteratedFDeriv ℝ 2 g 0).map_smul_univ (fun _ => u) (fun _ => 1)
  simpa using hs

/-- The aligned second angle derivative is controlled by the scaled rotation jet. -/
theorem angleLine_second_le {T : Periods G} {r : ℕ} {u N : ℝ} {o : G}
    {E : Finset (EdgeOf G)} {f : Config G n → 𝕜} {e v : Amb n}
    (h : IsFrame e v) (hr : 2 ≤ r) (hu : 0 < u) (d : G → ℝ)
    (hd : ∀ x, |d x| ≤ (1 + (T.graphDist x o : ℝ)) ^ 8)
    (hj : T.JetLe r u o E f N)
    (hs : ContDiffAt ℝ 2 (fun t : ℝ => f fun x => tilt h (t * d x)) 0) :
    ‖iteratedDeriv 2 (fun t : ℝ => f fun x => tilt h (t * d x)) 0‖ ≤ N / u ^ 2 := by
  obtain ⟨b, hb, hjet⟩ := hj
  let q : Config G n := fun _ => tilt h 0
  have hq : ∀ f ∈ E, ‖T.diff q f‖ < 4 * u := by
    intro f _
    simpa [q, Periods.diff] using (show 0 < 4 * u by positivity)
  have hpos (j : ℕ) (hj : j ≤ r) : 0 ≤ b j := by
    refine (norm_nonneg _).trans (hjet j hj q hq (fun _ _ => 0) (fun _ _ _ => ?_))
    simp only [Submodule.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity
  let g : ℝ → 𝕜 := fun t => f fun x => tilt h (t * d x)
  let A : Fin 2 → G → Skew n :=
    fun _ x => (u * d x) • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1
  have hA (j : Fin 2) (x : G) (p : Amb n) :
      ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) p‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖p‖ := by
    apply scaled_frame_bound h
    rw [abs_mul, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left (hd x) hu.le
  have hfun : (fun z => f (rotateSpins A z q)) =
      fun z : Fin 2 → ℝ => g (∑ j, z j * u) := by
    funext z
    simp only [A, q, g, rotateSpins_angles h]
    congr 1
    funext x
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 := hjet 2 hr q hq A hA
  rw [hfun, second_angle_pullback hs, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg u)] at h2
  apply (le_div_iff₀ (sq_pos_of_pos hu)).mpr
  rw [mul_comm]
  have hbudget := (Finset.single_le_sum (f := b)
    (fun j hj => hpos j (by simpa using hj)) (Finset.mem_range.mpr (by omega : 2 < r + 1)))
  exact h2.trans (hbudget.trans hb)

end SigmaModel.RawBulkTests
