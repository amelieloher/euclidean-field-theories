module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth
public import SigmaModel.Proofs.Obs.Jets.SpinJetOfRotationDeriv

/-! Local differentiation of the summable rotation jets for LogSmoothBounds (L1729–L1741).
The series argument follows Mathlib, Analysis/Calculus/SmoothSeries.lean (Apache 2.0).
-/

public section

namespace SigmaModel.LogSmooth

open Filter Set Metric Function ContinuousLinearMap
open scoped Topology

theorem series_on_ball {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {r : ℕ} {R : ℝ} {f : ι → E → W} {b : ι → ℝ}
    (hR : 0 < R) (hb : Summable b)
    (hf : ∀ i x, x ∈ ball (0 : E) R → ContDiffAt ℝ r (f i) x)
    (hbound : ∀ j ≤ r, ∀ i x, x ∈ ball (0 : E) R →
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ b i) :
    ContDiffAt ℝ r (fun x => ∑' i, f i x) 0 ∧
      (∀ j ≤ r, iteratedFDeriv ℝ j (fun x => ∑' i, f i x) 0 =
        ∑' i, iteratedFDeriv ℝ j (f i) 0) ∧
      ∀ j ≤ r, Summable (fun i => iteratedFDeriv ℝ j (f i) 0) := by
  let s := ball (0 : E) R
  have hs : IsOpen s := isOpen_ball
  have hc : IsPreconnected s := (convex_ball _ _).isPreconnected
  let g (j : ℕ) (x : E) := ∑' i, iteratedFDeriv ℝ j (f i) x
  have hd (j : ℕ) (hj : j < r) (x : E) (hx : x ∈ s) :
      HasFDerivAt (g j) (∑' i, fderiv ℝ (iteratedFDeriv ℝ j (f i)) x) x := by
    refine hasFDerivAt_tsum_of_isPreconnected hb hs hc ?_ ?_ hx ?_ hx
    · intro i y hy
      exact ((hf i y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast hj)).hasFDerivAt
    · intro i y hy
      rw [norm_fderiv_iteratedFDeriv]
      exact hbound _ (by omega) _ _ hy
    · exact Summable.of_norm_bounded hb (fun i => hbound _ hj.le _ _ hx)
  have he (j : ℕ) (hj : j ≤ r) :
      EqOn (iteratedFDeriv ℝ j (fun x => ∑' i, f i x)) (g j) s := by
    induction j with
    | zero =>
      intro x _
      simp only [g, iteratedFDeriv_zero_eq_comp, comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E W).symm.toContinuousLinearEquiv.map_tsum
    | succ j ih =>
      intro x hx
      have heq := ((ih (by omega)).eventuallyEq_of_mem (hs.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
      rw [iteratedFDeriv_succ_eq_comp_left, comp_apply, heq, (hd j (by omega) x hx).fderiv]
      simp only [g, iteratedFDeriv_succ_eq_comp_left, comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) W).symm.toContinuousLinearEquiv.map_tsum
  have hcont (j : ℕ) (hj : j ≤ r) : ContinuousOn (g j) s := by
    apply continuousOn_tsum _ hb
    · exact fun i x hx => hbound _ hj i x hx
    · intro i x hx
      exact ((hf i x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hj)).continuousWithinAt
  have hsm : ContDiffOn ℝ r (fun x => ∑' i, f i x) s := by
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn (hs.uniqueDiffOn : UniqueDiffOn ℝ s)]
    refine ⟨?_, ?_⟩
    · intro j hj
      apply (hcont j (by exact_mod_cast hj)).congr
      intro x hx
      change iteratedFDerivWithin ℝ j (fun x => ∑' i, f i x) s x = g j x
      rw [iteratedFDerivWithin_of_isOpen _ hs hx, he j hj hx]
    · intro j hj x hx
      have h := (hd j hj x hx).differentiableAt
      apply (h.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hs.mem_nhds hx] with y hy
      rw [iteratedFDerivWithin_of_isOpen _ hs hy, he j hj.le hy]
  exact ⟨hsm.contDiffAt (ball_mem_nhds _ hR), fun j hj => he j hj (mem_ball_self hR),
    fun j hj => hb.of_norm_bounded (fun i => hbound j hj i 0 (mem_ball_self hR))⟩

open Bg ObsJets

private theorem chart_smooth {I : Type*} [Fintype I] {n r : ℕ}
    {𝕜 : Type*} [RCLike 𝕜] (w : I → ℝ) (q : Config I n) (f : (I → Amb n) → 𝕜)
    (hw : ∀ i, 0 < w i)
    (hf : ∀ (m : ℕ) (A : Fin m → I → Skew n),
      ContDiffAt ℝ r (fun z => f (fun i => (rotateSpins A z q i : Amb n))) 0) :
    ContDiffAt ℝ r (f ∘ moveSpins w q) 0 := by
  have hre := (AmbientSmooth.proof r w q (RCLike.reCLM ∘ f) hw).mpr
    (fun m A => RCLike.reCLM.contDiff.contDiffAt.comp 0 (hf m A))
  have him := (AmbientSmooth.proof r w q (RCLike.imCLM ∘ f) hw).mpr
    (fun m A => RCLike.imCLM.contDiff.contDiffAt.comp 0 (hf m A))
  have h := (RCLike.ofRealCLM.contDiff.contDiffAt.comp 0 hre).add
    ((RCLike.ofRealCLM.contDiff.contDiffAt.comp 0 him).mul contDiffAt_const
      (g := fun _ => (RCLike.I : 𝕜)))
  convert h using 1
  funext x
  exact (RCLike.re_add_im (f (moveSpins w q x))).symm

theorem chart_bound {I : Type*} [Fintype I] {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (r : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (w : I → ℝ) (q : Config I n) (f : (I → Amb n) → 𝕜) (N : ℝ),
      (∀ i, 0 < w i ∧ w i ≤ 1) → 0 ≤ N →
      (∀ (m : ℕ) (A : Fin m → I → Skew n),
        ContDiffAt ℝ r (fun z => f (fun i => (rotateSpins A z q i : Amb n))) 0) →
      (∀ m ≤ r, ∀ A : Fin m → I → Skew n,
        (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          w i * ‖v‖) →
        ‖iteratedFDeriv ℝ m (fun z => f (fun i => (rotateSpins A z q i : Amb n))) 0
          (fun j => Pi.single j 1)‖ ≤ N) →
      ContDiffAt ℝ r (f ∘ moveSpins w q) 0 ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (f ∘ moveSpins w q) 0‖ ≤ C * N := by
  obtain ⟨D, hD, hd⟩ := liftedChart_bound r
  obtain ⟨C, hC, hc⟩ := inverse_chart_jet_bound r D hD
  refine ⟨C, hC, ?_⟩
  intro w q f N hw hN hs hb
  have hf := chart_smooth w q f (fun i => (hw i).1) hs
  refine ⟨hf, hc _ _ N hN hf (liftedChart_smooth w q) (liftedChart_zero _ _)
    (liftedChart_hasFDerivAt (fun i => (hw i).1) q).fderiv (hd hw q) ?_⟩
  intro j hj
  let R := fun v => f fun i => rotated (w i) (q i) (siteLift q i) v
  have he : R =ᶠ[𝓝 0] (f ∘ moveSpins w q) ∘ liftedChart w q :=
    (liftedChart_spec (fun i => (hw i).1) q).symm.fun_comp f
  have hf' : ContDiffAt ℝ j (f ∘ moveSpins w q) (liftedChart w q 0) := by
    simpa only [liftedChart_zero] using hf.of_le (show (j : WithTop ℕ∞) ≤ r by exact_mod_cast hj)
  have hr : ContDiffAt ℝ j R 0 :=
    (hf'.comp 0 (liftedChart_smooth w q)).congr_of_eventuallyEq he
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ he j).eq_of_nhds]
  apply multilinear_norm_le hN
  intro v hv
  let L := directionSum v
  have hl := iterated_linear_precomp L (f := R) (j := j) (x := 0)
    (by simpa only [map_zero] using hr)
  have hL := DFunLike.congr_fun hl (fun j => Pi.single j (1 : ℝ))
  simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    directionSum_single] at hL
  have hfun : R ∘ L = fun z : Fin j → ℝ => f fun i =>
      (rotateSpins (liftDirections w q v) z q i : Amb n) :=
    funext fun z => congrArg f (funext fun i => rotated_directionSum w q v z i)
  rw [← hL, hfun]
  exact hb j hj _ (liftDirections_bound (fun i => (hw i).1) q v hv)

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

/-- Uniform jets on a finite set of spins give termwise differentiation along every rotation path.
The constant for local convergence may depend on the path. -/
theorem rotation_series {I : Type*} [Fintype I] {J : Type*} {n r m : ℕ}
    {𝕜 : Type*} [RCLike 𝕜] (q : Config I n) (A : Fin m → I → Skew n)
    (good : Config I n → Prop) {f : J → Config I n → 𝕜} {b : J → ℝ} {w : ℝ}
    (hw : 0 < w ∧ w ≤ 1) (hb : Summable b) (hb0 : ∀ i, 0 ≤ b i)
    (hgood : ∀ᶠ z in 𝓝 (0 : Fin m → ℝ), good (rotateSpins A z q))
    (hs : ∀ i p, good p → ∀ (k : ℕ) (B : Fin k → I → Skew n),
      ContDiffAt ℝ r (fun z => f i (rotateSpins B z p)) 0)
    (hj : ∀ i p, good p → ∀ k ≤ r, ∀ B : Fin k → I → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (B j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => f i (rotateSpins B z p)) 0
        (fun j => Pi.single j 1)‖ ≤ b i) :
    ContDiffAt ℝ r (fun z => ∑' i, f i (rotateSpins A z q)) 0 ∧
      (∀ k ≤ r, iteratedFDeriv ℝ k (fun z => ∑' i, f i (rotateSpins A z q)) 0 =
        ∑' i, iteratedFDeriv ℝ k (fun z => f i (rotateSpins A z q)) 0) ∧
      ∀ k ≤ r, Summable (fun i => iteratedFDeriv ℝ k (fun z => f i (rotateSpins A z q)) 0) := by
  classical
  obtain ⟨C, hC, hchart⟩ := chart_bound (I := I) (n := n) (𝕜 := 𝕜) r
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
  exact series_on_ball hR (hb.mul_left K) (fun i z hz => (hpoint i z hz).1)
    (fun k hk i z hz => (hpoint i z hz).2 k hk)

end SigmaModel.LogSmooth

