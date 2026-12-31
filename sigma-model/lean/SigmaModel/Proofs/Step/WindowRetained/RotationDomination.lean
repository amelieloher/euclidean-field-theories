module

public import SigmaModel.Proofs.Exp.LogSmooth.Series

/-! Uniform local rotation domination for LowWindowRetainedBound, L2028–L2034.
Adapted from this project's Exp/LogSmooth/Series.lean, exposing the pointwise
majorant before the summation over indices. -/

public section

namespace SigmaModel.WindowRetained

open Filter Set Metric Function ContinuousLinearMap Bg ObsJets
open scoped Topology

private theorem local_comp_bound {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → V} {g : V → W} {x : E} {j : ℕ} {N D : ℝ} (hN : 0 ≤ N) (hD : 1 ≤ D)
    (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g (f x))
    (hb : ∀ k ≤ j, ‖iteratedFDeriv ℝ k g (f x)‖ ≤ N)
    (hc : ∀ k ≤ j, ‖iteratedFDeriv ℝ k f x‖ ≤ D) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ Fintype.card (OrderedFinpartition j) * (N * D ^ j) := by
  classical
  rw [iteratedFDeriv_comp hg hf le_rfl, FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : OrderedFinpartition j, N * D ^ j := by
      apply Finset.sum_le_sum
      intro c _
      apply multilinear_norm_le (by positivity)
      intro v hv
      change ‖iteratedFDeriv ℝ c.length g (f x)
        (fun i => iteratedFDeriv ℝ (c.partSize i) f x (fun k => v (c.emb i k)))‖ ≤ _
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul (hb _ c.length_le) ?_ (by positivity) hN)
      calc
        _ ≤ ∏ _ : Fin c.length, D := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro i _
          exact (ContinuousMultilinearMap.unit_le_opNorm _
            ((pi_norm_le_iff_of_nonneg zero_le_one).2 (fun k => hv (c.emb i k)))).trans
              (hc _ (c.partSize_le i))
        _ = D ^ c.length := by simp
        _ ≤ D ^ j := pow_le_pow_right₀ hD c.length_le
    _ = _ := by simp [nsmul_eq_mul]

private theorem rotation_path_smooth {I : Type*} [Fintype I] {n m : ℕ}
    (q : Config I n) (A : Fin m → I → Skew n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Fin m → ℝ => fun i => (rotateSpins A z q i : Amb n)) := by
  apply contDiff_pi.mpr
  intro i
  have he : (fun z => (rotateSpins A z q i : Amb n)) =
      rotated 1 (q i) (parameterGenerator (fun j => A j i) 1) := by
    funext z
    rw [rotateSpins_ambient, rotated, parameterGenerator_apply]
    simp
  rw [he]
  exact rotated_smooth _ _ _

private theorem ambient_unit {I : Type*} {n : ℕ} (q : Config I n) :
    (fun i => normalizeVector (q i : Amb n)) = fun i => (q i : Amb n) := by
  funext i
  simp [normalizeVector]

/-- Uniform mixed rotation jets imply a common local bound on all parameter derivatives,
with a multiplier independent of the integrand index. -/
theorem rotation_local_majorant {I : Type*} [Fintype I] {J : Type*} {n r m : ℕ}
    {𝕜 : Type*} [RCLike 𝕜] (q : Config I n) (A : Fin m → I → Skew n)
    (good : Config I n → Prop) {f : J → Config I n → 𝕜} {b : J → ℝ} {w : ℝ}
    (hw : 0 < w ∧ w ≤ 1) (hb0 : ∀ i, 0 ≤ b i)
    (hgood : ∀ᶠ z in 𝓝 (0 : Fin m → ℝ), good (rotateSpins A z q))
    (hs : ∀ i p, good p → ∀ (k : ℕ) (B : Fin k → I → Skew n),
      ContDiffAt ℝ r (fun z => f i (rotateSpins B z p)) 0)
    (hj : ∀ i p, good p → ∀ k ≤ r, ∀ B : Fin k → I → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (B j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => f i (rotateSpins B z p)) 0
        (fun j => Pi.single j 1)‖ ≤ b i) :
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧ ∀ i z, z ∈ ball (0 : Fin m → ℝ) R →
      ContDiffAt ℝ r (fun y => f i (rotateSpins A y q)) z ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun y => f i (rotateSpins A y q)) z‖ ≤ K * b i := by
  classical
  obtain ⟨C, hC, hchart⟩ := LogSmooth.chart_bound (I := I) (n := n) (𝕜 := 𝕜) r
  let path := fun z : Fin m → ℝ => fun i => (rotateSpins A z q i : Amb n)
  have hp := rotation_path_smooth q A
  let D : ℝ := 1 + w⁻¹ * (1 + ∑ k ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ k path 0‖)
  have hD : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hw.1.le) (by positivity))
  have hnear : ∀ᶠ z in 𝓝 (0 : Fin m → ℝ), ∀ k ≤ r,
      ‖iteratedFDeriv ℝ k path z‖ < 1 + ‖iteratedFDeriv ℝ k path 0‖ := by
    have h (k : Fin (r + 1)) : ∀ᶠ z in 𝓝 (0 : Fin m → ℝ),
        ‖iteratedFDeriv ℝ (k : ℕ) path z‖ < 1 + ‖iteratedFDeriv ℝ (k : ℕ) path 0‖ :=
      (((hp.continuous_iteratedFDeriv (by simp)).norm.continuousAt).eventually_lt
        continuousAt_const (by linarith))
    filter_upwards [Filter.eventually_all.mpr h] with z hz k hk
    exact hz ⟨k, by omega⟩
  obtain ⟨R, hR, hRgood⟩ := Metric.eventually_nhds_iff.mp (hgood.and hnear)
  let L : ℝ := ∑ k ∈ Finset.range (r + 1), (Fintype.card (OrderedFinpartition k) : ℝ)
  have hL : 0 ≤ L := by positivity
  let K := L * (C * D ^ r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (i : J) (z : Fin m → ℝ) (hz : z ∈ ball 0 R) :
      ContDiffAt ℝ r (fun y => f i (rotateSpins A y q)) z ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun y => f i (rotateSpins A y q)) z‖ ≤ K * b i := by
    have hz' := hRgood (mem_ball.mp hz)
    let p := rotateSpins A z q
    let ext : (I → Amb n) → 𝕜 := fun v => f i fun x =>
      if h : ‖v x‖ = 1 then ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using h⟩
      else q x
    have hext (v : Config I n) : ext (fun x => (v x : Amb n)) = f i v := by
      unfold ext
      apply congrArg (f i)
      funext x
      simp
    have hx (k : ℕ) (B : Fin k → I → Skew n) :
        (fun y => ext (fun x => (rotateSpins B y p x : Amb n))) =
          fun y => f i (rotateSpins B y p) := funext fun y => hext _
    obtain ⟨hsm, hbd⟩ := hchart (fun _ => w) p ext (b i) (fun _ => hw) (hb0 i)
      (fun k B => hx k B ▸ hs i p hz'.1 k B)
      (fun k hk B hB => hx k B ▸ hj i p hz'.1 k hk B hB)
    let v : (Fin m → ℝ) → I → Amb n := fun y => w⁻¹ • (path y - path z)
    have hv : ContDiff ℝ r v := (hp.of_le (by simp)).sub contDiff_const |>.const_smul _
    have hv0 : v z = 0 := by simp [v]
    have he : (ext ∘ moveSpins (fun _ => w) p) ∘ v =
        fun y => f i (rotateSpins A y q) := by
      funext y
      change ext (moveSpins (fun _ => w) p (v y)) = _
      rw [← hext (rotateSpins A y q)]
      congr 1
      rw [← ambient_unit (rotateSpins A y q)]
      funext x
      simp [moveSpins, v, path, p, smul_smul, mul_inv_cancel₀ hw.1.ne']
    have hsm' : ContDiffAt ℝ r (ext ∘ moveSpins (fun _ => w) p) (v z) := by
      rwa [hv0]
    refine ⟨he ▸ hsm'.comp z hv.contDiffAt, fun k hk => ?_⟩
    rw [← he]
    have hvb (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j v z‖ ≤ D := by
      by_cases hzero : j = 0
      · subst j
        rw [norm_iteratedFDeriv_zero, hv0, norm_zero]
        exact zero_le_one.trans hD
      · have hjr : j ≤ r := hj.trans hk
        have hsub : iteratedFDeriv ℝ j (fun y => path y - path z) z =
            iteratedFDeriv ℝ j path z := by
          change iteratedFDeriv ℝ j (path - fun _ => path z) z = _
          rw [iteratedFDeriv_sub_apply ((hp.of_le (by simp)).contDiffAt) contDiffAt_const,
            iteratedFDeriv_const_of_ne hzero]
          simp [path]
        rw [show v = fun y => w⁻¹ • (path y - path z) from rfl,
          iteratedFDeriv_const_smul_apply' ((hp.of_le (by simp)).contDiffAt.sub contDiffAt_const),
          hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw.1)]
        have hsum := Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k path 0‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : j < r + 1))
        dsimp [D]
        nlinarith [mul_le_mul_of_nonneg_left (hz'.2 j hjr).le (inv_nonneg.mpr hw.1.le),
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hw.1.le)]
    have hcomp := local_comp_bound (mul_nonneg hC.le (hb0 i)) hD
      (hv.contDiffAt.of_le (by exact_mod_cast hk))
      (hsm'.of_le (by exact_mod_cast hk))
      (fun j hj => by rw [hv0]; exact hbd j (hj.trans hk)) hvb
    refine hcomp.trans ?_
    have hcard : (Fintype.card (OrderedFinpartition k) : ℝ) ≤ L :=
      Finset.single_le_sum (f := fun j => (Fintype.card (OrderedFinpartition j) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega : k < r + 1))
    dsimp [K]
    calc
      _ ≤ L * (C * b i * D ^ r) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hk)
          (mul_nonneg hC.le (hb0 i)))
          (mul_nonneg (mul_nonneg hC.le (hb0 i)) (pow_nonneg (zero_le_one.trans hD) _)) hL
      _ = _ := by ring
  exact ⟨R, K, hR, hK, hpoint⟩

end SigmaModel.WindowRetained
