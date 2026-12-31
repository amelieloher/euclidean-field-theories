module

public import SigmaModel.Statements.Spin.Expansion
import SigmaModel.Proofs.Model.Norm.HarmonicNorm
import SigmaModel.Proofs.Bg.Sphere.Harmonics.Differential
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# SpinHarmonicJetRows

The chart jet and its weighted coefficient bounds at L3479–L3486 and L3721–L3727.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel

noncomputable section

/-! The graph formula near the pole and its derivatives along chart rays. -/

private def jetGraph {n : ℕ} (w : Amb n × Amb n) : Amb n :=
  Real.sqrt (1 - ‖Bg.spinProj w.1 w.2‖ ^ 2) • w.1 + Bg.spinProj w.1 w.2

private theorem jetGraph_zero {n : ℕ} (a : Amb n) : jetGraph (a, 0) = a := by
  simp [jetGraph, Bg.spinProj]

private theorem jetGraph_smooth {n : ℕ} (a : Amb n) :
    ContDiffAt ℝ (⊤ : ℕ∞) jetGraph (a, (0 : Amb n)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun w : Amb n × Amb n => Bg.spinProj w.1 w.2) := by
    unfold Bg.spinProj
    exact contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst)
  have hs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Amb n × Amb n => 1 - ‖Bg.spinProj w.1 w.2‖ ^ 2) (a, 0) :=
    contDiffAt_const.sub (h.contDiffAt.norm_sq ℝ)
  exact (hs.sqrt (by simp [Bg.spinProj])).smul contDiff_fst.contDiffAt |>.add h.contDiffAt

private theorem jetProj_norm {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖Bg.spinProj e v‖ ≤ ‖v‖ := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Bg.spinProj, norm_sub_sq_real, real_inner_smul_right, real_inner_comm v (e : Amb n),
    norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪(e : Amb n), v⟫]

private theorem jetGraph_ray {n : ℕ} (e : Sph n) (v : Amb n) (t : ℝ)
    (h : Bg.SpinTangent e) (hh : (h : Amb n) = Bg.spinProj e v) :
    Bg.spinGraphChart e (t • h) = jetGraph (e, t • v) := by
  have hp : Bg.spinProj (e : Amb n) (t • v) = t • Bg.spinProj (e : Amb n) v := by
    simp [Bg.spinProj, real_inner_smul_right, smul_sub, smul_smul]
  have hn : ‖t • (h : Amb n)‖ = ‖t • h‖ := rfl
  simp only [jetGraph, Bg.spinGraphChart, hp, ← hh, Submodule.coe_smul, hn]

private theorem jetGraph_mem_sphere {n : ℕ} (e : Sph n) (w : Bg.SpinTangent e)
    (hw : ‖w‖ < 1) : Bg.spinGraphChart e w ∈ Metric.sphere (0 : Amb n) 1 := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [Metric.mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Bg.spinGraphChart, norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero,
    add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by nlinarith [norm_nonneg w])]
  change 1 - ‖w‖ ^ 2 + ‖w‖ ^ 2 = 1 ^ 2
  ring

private theorem jetChart_germ {X : Type} {n : ℕ} (e : Sph n) {σ : ℝ} (hσ : 0 < σ)
    (z : X × Fin n → ℝ) (x : X)
    (hz : ‖(WithLp.toLp 2 fun i => z (x, i) : Amb n)‖ < σ ^ 20) :
    (fun t : ℝ => (spinChartReadAmbient e t σ z x : Amb n)) =ᶠ[𝓝 0]
      fun t => jetGraph (e, t • (WithLp.toLp 2 fun i => z (x, i) : Amb n)) := by
  classical
  let w := spinChartProject e z x
  have hw : ‖w‖ / σ ^ 20 ≤ 1 := by
    rw [div_le_iff₀ (pow_pos hσ _), one_mul]
    exact (jetProj_norm e _).trans hz.le
  have hclip : spinChartClip σ w = w := by
    unfold spinChartClip Bg.descendingCutoff
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (by norm_num)), sub_zero, one_smul]
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, ‖t • w‖ < 1 :=
    (show Continuous (fun t : ℝ => ‖t • w‖) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simp)
  filter_upwards [hevent] with t ht
  unfold spinChartReadAmbient spinChartPoint
  change ((if h : Bg.spinGraphChart e (t • spinChartClip σ w) ∈ Metric.sphere 0 1 then
    ⟨_, h⟩ else e : Sph n) : Amb n) = _
  rw [hclip, dite_eq_left (jetGraph_mem_sphere e _ ht)]
  exact jetGraph_ray e _ t w rfl



private theorem jetHarmonic_smooth {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (harmonic l) (e : Amb n) := by
  let P := (symTraceless n l).starProjection
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun v : Amb n => P (tensorPow l v)) :=
    P.contDiff.comp ((show ContDiff ℝ ⊤ (tensorPow l : Amb n → Tensor n l) from
      Bg.Harmonics.spinPower_smooth).of_le le_top)
  have hne : P (tensorPow l (e : Amb n)) ≠ 0 :=
    norm_pos_iff.mp (HarmonicNorm.proof n l hn hl e).1
  exact ((hP.contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hP.contDiffAt

private theorem jetDeriv_comp_linear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] E) (f : E → F) (x : G) (k : ℕ)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := k) (by simp) (by simp)
  obtain ⟨u, hus, huo, hxu⟩ := mem_nhds_iff.mp hs
  have hpre := L.continuous.isOpen_preimage u huo
  have hx : x ∈ L ⁻¹' u := hxu
  rw [← iteratedFDerivWithin_of_isOpen k hpre hx,
    L.iteratedFDerivWithin_comp_right (hfs.mono hus) huo.uniqueDiffOn hpre.uniqueDiffOn
      hxu le_rfl,
    iteratedFDerivWithin_of_isOpen k huo hxu]

private theorem jetGraph_slice_smooth {n : ℕ} (a : Amb n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Amb n => jetGraph (a, v)) 0 :=
  (jetGraph_smooth a).fun_comp 0 (contDiffAt_const.prodMk contDiffAt_id)

private theorem jetGraph_slice_deriv {n k : ℕ} (a : Amb n) (v : Fin k → Amb n) :
    iteratedFDeriv ℝ k (fun b : Amb n => jetGraph (a, b)) 0 v =
      iteratedFDeriv ℝ k jetGraph (a, 0) (fun i => (0, v i)) := by
  let L := ContinuousLinearMap.inr ℝ (Amb n) (Amb n)
  let f := fun w : Amb n × Amb n => jetGraph ((a, 0) + w)
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) f (L 0) := by
    have hadd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Amb n × Amb n => (a, 0) + w) 0 :=
      contDiffAt_const.add contDiffAt_id
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) jetGraph ((a, 0) + (0 : Amb n × Amb n)) := by
      simpa only [add_zero] using jetGraph_smooth a
    simpa only [map_zero, f] using hg.fun_comp 0 hadd
  rw [show (fun b : Amb n => jetGraph (a, b)) = f ∘ L by
    funext b
    simp [f, L]]
  rw [jetDeriv_comp_linear L f 0 k hf, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [show iteratedFDeriv ℝ k f 0 = iteratedFDeriv ℝ k jetGraph (a, 0) by
    simpa [f] using
      (iteratedFDeriv_comp_add_left (f := @jetGraph n) k (a, 0) (0 : Amb n × Amb n))]
  rfl

private theorem jetGraph_ray_smooth {n : ℕ} (e v : Amb n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => jetGraph (e, t • v)) 0 := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun b : Amb n => jetGraph (e, b)) ((0 : ℝ) • v) := by
    simpa only [zero_smul] using jetGraph_slice_smooth e
  exact h.fun_comp (f := fun t : ℝ => t • v) 0 (by fun_prop)

private def jetMean {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (p : X → ℝ)
    (z : X × Fin n → ℝ) (t : ℝ) : Amb n :=
  ∑ x, p x • jetGraph (e, t • (WithLp.toLp 2 fun i => z (x, i) : Amb n))

private theorem jetMean_zero {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    (p : X → ℝ) (hp : ∑ x, p x = 1) (z : X × Fin n → ℝ) : jetMean e p z 0 = e := by
  simp [jetMean, jetGraph_zero, ← Finset.sum_smul, hp]

private theorem jetMean_smooth {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    (p : X → ℝ) (z : X × Fin n → ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jetMean e p z) 0 := by
  exact ContDiffAt.sum fun x _ => (jetGraph_ray_smooth (e : Amb n) _).const_smul (p x)

private theorem jetMean_deriv {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    (p : X → ℝ) (z : X × Fin n → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (jetMean e p z) 0 (fun _ => 1) =
      ∑ x, p x • iteratedFDeriv ℝ k (fun v : Amb n => jetGraph (e, v)) 0
        (fun _ => WithLp.toLp 2 fun i => z (x, i)) := by
  have h (x : X) : ContDiffAt ℝ k
      (fun t : ℝ => jetGraph (e, t • (WithLp.toLp 2 fun i => z (x, i) : Amb n))) 0 := by
    exact (jetGraph_ray_smooth (e : Amb n) _).of_le (by simp)
  unfold jetMean
  rw [iteratedFDeriv_fun_sum_apply (fun x _ => (h x).const_smul (p x))]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (a := p x) (h x)]
  simp only [smul_apply]
  congr 1
  let v : Amb n := WithLp.toLp 2 fun i => z (x, i)
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  change iteratedFDeriv ℝ k ((fun b : Amb n => jetGraph (e, b)) ∘ L) 0 _ = _
  have hL : ContDiffAt ℝ (⊤ : ℕ∞) (fun b : Amb n => jetGraph (e, b)) (L 0) := by
    simpa only [map_zero] using jetGraph_slice_smooth (e : Amb n)
  rw [jetDeriv_comp_linear L _ 0 k hL, map_zero]
  simp [L, v]

private theorem jetPrediction_germ {X : Type} [Fintype X] {n l : ℕ}
    (e : Sph n) {σ : ℝ} (hσ : 0 < σ) (p : X → ℝ) (hp : ∑ x, p x = 1)
    (z : X × Fin n → ℝ)
    (hz : ∀ x, ‖(WithLp.toLp 2 fun i => z (x, i) : Amb n)‖ < σ ^ 20) :
    (fun t : ℝ => spinLinear l p (fun x => spinChartReadAmbient e t σ z x)) =ᶠ[𝓝 0]
      harmonic l ∘ jetMean e p z := by
  have hcharts : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, (spinChartReadAmbient e t σ z x : Amb n) =
      jetGraph (e, t • (WithLp.toLp 2 fun i => z (x, i) : Amb n)) :=
    Filter.eventually_all.mpr fun x => jetChart_germ e hσ z x (hz x)
  have hnorm : ContinuousAt (fun t => ‖jetMean e p z t‖) 0 :=
    (jetMean_smooth e p z).continuousAt.norm
  have hlarge : ∀ᶠ t : ℝ in 𝓝 0, (3 / 4 : ℝ) < ‖jetMean e p z t‖ :=
    continuousAt_const.eventually_lt hnorm (by rw [jetMean_zero e p hp z]; simp; norm_num)
  filter_upwards [hcharts, hlarge] with t ht hs
  have hm : (∑ x, p x • (spinChartReadAmbient e t σ z x : Amb n)) = jetMean e p z t :=
    Finset.sum_congr rfl fun x _ => congrArg (p x • ·) (ht x)
  simp only [spinLinear, hm, Function.comp_apply, selector, ite_eq_left hs.le, one_smul,
    ite_eq_right (show ¬ ‖jetMean e p z t‖ ≤ 1 / 2 by linarith)]

/-! Each block of the chain-rule partition chooses one site of the prediction row. -/

private def jetBlock {n l m : ℕ} (e : Sph n) (c : OrderedFinpartition m) :
    Amb n [×m]→L[ℝ] Tensor n l :=
  c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length (harmonic l) (e : Amb n))
    (fun b => iteratedFDeriv ℝ (c.partSize b) (fun w : Amb n => jetGraph (e, w)) 0)

private def jetBlockCoeff {n l m : ℕ} (e : Sph n) (j : Fin l → Fin n)
    (c : OrderedFinpartition m) (k : Fin m → Fin n) : ℝ :=
  (m.factorial : ℝ)⁻¹ * jetBlock e c (fun i => EuclideanSpace.basisFun (Fin n) ℝ (k i)) j

private abbrev JetIndex (X : Type) (n m : ℕ) :=
  Σ c : OrderedFinpartition m, (Fin c.length → X) × (Fin m → Fin n)

private def jetIndexImage {X : Type} {n m : ℕ} (a : JetIndex X n m) (i : Fin m) :
    X × Fin n :=
  (a.2.1 (a.1.index i), a.2.2 i)

private def rowProduct {X : Type} {r : ℕ} (p : X → ℝ) (s : Fin r → X) : ℝ :=
  ∏ i, p (s i)

private theorem rowProduct_mass {X : Type} [Fintype X] (r : ℕ) (p : X → ℝ) :
    ∑ s : Fin r → X, |rowProduct p s| = (∑ a, |p a|) ^ r := by
  classical
  simp only [rowProduct, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin r) (a : X) => |p a|)]
  simp

private theorem rowProduct_diff {X : Type} [Fintype X] (r : ℕ) (p q : X → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hp : ∑ a, |p a| ≤ K) (hq : ∑ a, |q a| ≤ K) :
    ∑ s : Fin r → X, |rowProduct p s - rowProduct q s| ≤
      (K + 1) ^ r * ∑ a, |p a - q a| := by
  classical
  induction r with
  | zero => simp [rowProduct, Finset.sum_nonneg]
  | succ r ih =>
    let D := ∑ a, |p a - q a|
    let B := (K + 1) ^ r
    have hmass : ∑ s : Fin r → X, |rowProduct p s| ≤ B := by
      rw [rowProduct_mass]
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (hp.trans (by linarith)) _
    have hterm (a : X) (s : Fin r → X) :
        |p a * rowProduct p s - q a * rowProduct q s| ≤
          |p a - q a| * |rowProduct p s| + |q a| * |rowProduct p s - rowProduct q s| := by
      rw [show p a * rowProduct p s - q a * rowProduct q s =
        (p a - q a) * rowProduct p s + q a * (rowProduct p s - rowProduct q s) by ring]
      simpa only [abs_mul] using abs_add_le
        ((p a - q a) * rowProduct p s) (q a * (rowProduct p s - rowProduct q s))
    calc
      _ = ∑ a : X, ∑ s : Fin r → X,
          |p a * rowProduct p s - q a * rowProduct q s| := by
        rw [← Fintype.sum_prod_type (fun t : X × (Fin r → X) =>
          |p t.1 * rowProduct p t.2 - q t.1 * rowProduct q t.2|)]
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => X)).symm
        intro s
        obtain ⟨⟨a, u⟩, rfl⟩ :=
          (Fin.consEquiv (fun _ : Fin (r + 1) => X)).surjective s
        simp [rowProduct, Fin.prod_univ_succ]
      _ ≤ ∑ a : X, ∑ s : Fin r → X,
          (|p a - q a| * |rowProduct p s| + |q a| * |rowProduct p s - rowProduct q s|) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ => hterm a s
      _ = D * (∑ s : Fin r → X, |rowProduct p s|) +
          (∑ a, |q a|) * (∑ s : Fin r → X, |rowProduct p s - rowProduct q s|) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, D]
      _ ≤ D * B + K * (B * D) := by
        gcongr
      _ = _ := by dsimp [B, D]; rw [pow_succ]; ring

private def groupCoeff {S T : Type} [Fintype S] [DecidableEq T] (g : S → T)
    (a : S → ℝ) (v : T) : ℝ :=
  ∑ i ∈ Finset.univ with g i = v, a i

private theorem groupCoeff_eval {S T : Type} [Fintype S] [Fintype T] [DecidableEq T]
    (g : S → T) (a : S → ℝ) (b : T → ℝ) :
    ∑ v, groupCoeff g a v * b v = ∑ i, a i * b (g i) := by
  unfold groupCoeff
  simp only [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ g (fun i => a i * b (g i))]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

private theorem groupCoeff_bound {S T : Type} [Fintype S] [Fintype T] [DecidableEq T]
    (g : S → T) (a : S → ℝ) (w : T → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∑ v, |groupCoeff g a v| * w v ≤ ∑ i, |a i| * w (g i) := by
  rw [← groupCoeff_eval g (fun i => |a i|) w]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hw v)

private theorem groupCoeff_sub {S T : Type} [Fintype S] [DecidableEq T] (g : S → T)
    (a b : S → ℝ) (v : T) :
    groupCoeff g a v - groupCoeff g b v = groupCoeff g (fun i => a i - b i) v := by
  simp [groupCoeff, Finset.sum_sub_distrib]

private theorem jetPartition_eval {X : Type} [Fintype X] {n l m : ℕ}
    (e : Sph n) (p : X → ℝ) (z : X × Fin n → ℝ) (c : OrderedFinpartition m) :
    ((ftaylorSeries ℝ (harmonic l) (e : Amb n)).compAlongOrderedFinpartition
      (ftaylorSeries ℝ (jetMean e p z) 0) c) (fun _ => 1) =
      ∑ s : Fin c.length → X, rowProduct p s • jetBlock e c
        (fun i => WithLp.toLp 2 fun k => z (s (c.index i), k)) := by
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, Function.comp_def,
    jetMean_deriv]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  congr 1
  simp only [jetBlock, OrderedFinpartition.compAlongOrderFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, Function.comp_def]
  congr 1
  funext b
  have h (i : Fin (c.partSize b)) : c.index (c.emb b i) = b :=
    congrArg Sigma.fst (c.equivSigma.symm_apply_apply ⟨b, i⟩)
  simp only [h]

private theorem jetTensor_sum_apply {I A : Type} [Fintype I] [Fintype A]
    (v : A → EuclideanSpace ℝ I) (j : I) : (∑ a, v a) j = ∑ a, v a j :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) v Finset.univ

private theorem jetBlock_eval {X : Type} {n l m : ℕ} (e : Sph n)
    (j : Fin l → Fin n) (c : OrderedFinpartition m) (s : Fin c.length → X)
    (z : X × Fin n → ℝ) :
    (m.factorial : ℝ)⁻¹ * jetBlock e c
      (fun i => WithLp.toLp 2 fun k => z (s (c.index i), k)) j =
      ∑ k : Fin m → Fin n, jetBlockCoeff e j c k * ∏ i, z (s (c.index i), k i) := by
  have h (i : Fin m) :
      (WithLp.toLp 2 fun k => z (s (c.index i), k) : Amb n) =
        ∑ k, z (s (c.index i), k) • EuclideanSpace.basisFun (Fin n) ℝ k := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
        (WithLp.toLp 2 fun k => z (s (c.index i), k) : Amb n)).symm
  simp_rw [h]
  rw [ContinuousMultilinearMap.map_sum]
  simp_rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [jetTensor_sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, jetBlockCoeff]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem jetExpansion {X : Type} [Fintype X] {n l m : ℕ}
    (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n) {σ : ℝ} (hσ : 0 < σ)
    (p : X → ℝ) (hp : ∑ x, p x = 1) (z : X × Fin n → ℝ)
    (hz : ∀ x, ‖(WithLp.toLp 2 fun i => z (x, i) : Amb n)‖ < σ ^ 20)
    (j : Fin l → Fin n) :
    spinHarmonicJet e σ p m z j =
      ∑ a : JetIndex X n m, (jetBlockCoeff e j a.1 a.2.2 * rowProduct p a.2.1) *
        ∏ i, z (jetIndexImage a i) := by
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (harmonic l) (jetMean e p z 0) := by
    rw [jetMean_zero e p hp z]
    exact jetHarmonic_smooth hn hl e
  unfold spinHarmonicJet
  rw [(jetPrediction_germ e hσ p hp z hz).iteratedDeriv_eq m,
    iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp hs (jetMean_smooth e p z)
      (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞)),
    jetMean_zero e p hp z]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply, jetPartition_eval,
    PiLp.smul_apply, jetTensor_sum_apply, smul_eq_mul, Finset.mul_sum, Fintype.sum_sigma,
    Fintype.sum_prod_type, jetIndexImage]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, jetBlock_eval e j c s z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem jetUniform_deriv {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f : E → F) (g : Amb n → E) (hg : Continuous g)
    (hf : ∀ e : Sph n, ContDiffAt ℝ (⊤ : ℕ∞) f (g e)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k ≤ m, ∀ e : Sph n, ‖iteratedFDeriv ℝ k f (g e)‖ ≤ M := by
  have h (k : Fin (m + 1)) : BddAbove
      ((fun a => ‖iteratedFDeriv ℝ (k : ℕ) f (g a)‖) '' Metric.sphere (0 : Amb n) 1) := by
    apply (isCompact_sphere (0 : Amb n) 1).bddAbove_image
    intro a ha
    have hder := (hf ⟨a, ha⟩).continuousAt_iteratedFDeriv
      (k := (k : ℕ)) (by simp)
    exact ((hder.comp hg.continuousAt).norm).continuousWithinAt
  choose b hb using h
  refine ⟨1 + ∑ k, max 0 (b k), le_add_of_nonneg_right (by positivity), fun k hk e => ?_⟩
  let i : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have he : ‖iteratedFDeriv ℝ k f (g e)‖ ≤ b i :=
    hb i ⟨(e : Amb n), e.property, rfl⟩
  exact he.trans ((le_max_right _ _).trans
    ((Finset.single_le_sum (fun j _ => le_max_left 0 (b j)) (Finset.mem_univ i)).trans
      (by linarith)))

private theorem jetBlockCoeff_bound {n l m : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) :
    ∃ M : ℝ, 0 < M ∧ ∀ (e : Sph n) (j : Fin l → Fin n) (c : OrderedFinpartition m)
      (k : Fin m → Fin n), |jetBlockCoeff e j c k| ≤ M := by
  obtain ⟨H, hH, hH'⟩ := jetUniform_deriv m (harmonic l : Amb n → Tensor n l)
    id continuous_id (jetHarmonic_smooth hn hl)
  obtain ⟨G, hG, hG'⟩ := jetUniform_deriv m (@jetGraph n)
    (fun a => (a, 0)) (continuous_id.prodMk continuous_const) (fun e => jetGraph_smooth (e : Amb n))
  refine ⟨(m.factorial : ℝ)⁻¹ * (H * G ^ m), by positivity, fun e j c k => ?_⟩
  let v := fun i => EuclideanSpace.basisFun (Fin n) ℝ (k i)
  have hv (i : Fin m) : ‖v i‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  let Q := fun b : Fin c.length =>
    iteratedFDeriv ℝ (c.partSize b) (fun w : Amb n => jetGraph (e, w)) 0
      (v ∘ c.emb b)
  have hQ (b : Fin c.length) : ‖Q b‖ ≤ G := by
    unfold Q
    rw [jetGraph_slice_deriv]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simpa [Prod.norm_def, Function.comp_apply, hv] using hG' _ (c.partSize_le b) e
  have hblock : ‖jetBlock (l := l) e c v‖ ≤ H * G ^ m := by
    change ‖iteratedFDeriv ℝ c.length (harmonic l) (e : Amb n) Q‖ ≤ _
    calc
      _ ≤ ‖iteratedFDeriv ℝ c.length (harmonic l) (e : Amb n)‖ * ∏ b, ‖Q b‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ H * ∏ _ : Fin c.length, G := by
        exact mul_le_mul (hH' _ c.length_le e)
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ => hQ b))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ ≤ _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG c.length_le) (by positivity)
  rw [jetBlockCoeff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m.factorial : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    ((PiLp.norm_apply_le (jetBlock e c v) j).trans hblock) (by positivity)

/-! The exponential weights and the telescoping estimate for row differences. -/

private theorem jetIndex_weight {X : Type} {n m : ℕ} (d : X → ℝ)
    (hd : ∀ x, 0 ≤ d x) {η : ℝ} (hη : 0 ≤ η) (a : JetIndex X n m) :
    Real.exp ((η / (m + 1)) * ∑ i, d (jetIndexImage a i).1) ≤
      ∏ b, Real.exp (η * d (a.2.1 b)) := by
  rcases a with ⟨c, s, k⟩
  have hindex (b : Fin c.length) (i : Fin (c.partSize b)) : c.index (c.emb b i) = b :=
    congrArg Sigma.fst (c.equivSigma.symm_apply_apply ⟨b, i⟩)
  change Real.exp ((η / (m + 1)) * ∑ i, d (s (c.index i))) ≤ ∏ b, Real.exp (η * d (s b))
  rw [← c.sum_sigma_eq_sum (fun i => d (s (c.index i))), ← Real.exp_sum]
  simp only [hindex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hd _)
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hb : (c.partSize b : ℝ) ≤ (m : ℝ) + 1 := by
    have h := c.partSize_le b
    exact_mod_cast (Nat.le_succ_of_le h)
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  exact mul_le_mul_of_nonneg_left hb hη

private theorem rowProduct_scale {X : Type} {r : ℕ} (w p : X → ℝ)
    (s : Fin r → X) :
    rowProduct (fun x => w x * p x) s = rowProduct w s * rowProduct p s :=
  Finset.prod_mul_distrib

private theorem jetTerms_bound {X : Type} [Fintype X] {n m : ℕ}
    (L : OrderedFinpartition m → (Fin m → Fin n) → ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hL : ∀ c k, |L c k| ≤ M) (w : JetIndex X n m → ℝ)
    (hw : ∀ a, 0 ≤ w a) (u U : ∀ c : OrderedFinpartition m, (Fin c.length → X) → ℝ)
    (hu : ∀ a, |u a.1 a.2.1| * w a ≤ |U a.1 a.2.1|)
    (hU : ∀ c, ∑ s, |U c s| ≤ T) :
    ∑ a : JetIndex X n m, |L a.1 a.2.2 * u a.1 a.2.1| * w a ≤
      M * ((Fintype.card (OrderedFinpartition m) : ℝ) *
        ((Fintype.card (Fin m → Fin n) : ℝ) * T)) := by
  calc
    _ ≤ M * ∑ a : JetIndex X n m, |U a.1 a.2.1| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hL a.1 a.2.2) (mul_nonneg (abs_nonneg _) (hw a))).trans
        (mul_le_mul_of_nonneg_left (hu a) hM)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      rw [Fintype.sum_sigma]
      calc
        _ ≤ ∑ _ : OrderedFinpartition m, (Fintype.card (Fin m → Fin n) : ℝ) * T := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hU c) (by positivity)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem SpinHarmonicJetRows.proof : SpinHarmonicJetRows.Stmt := by
  classical
  intro n l m hn hl _ η K hη hK
  obtain ⟨M, hM, hΛ⟩ := jetBlockCoeff_bound (m := m) (by omega : 2 ≤ n) hl
  let P := (K + 1) ^ m
  let N := M * (Fintype.card (OrderedFinpartition m) : ℝ) *
    (Fintype.card (Fin m → Fin n) : ℝ)
  let C := 1 + N * P
  refine ⟨η / (m + 1), C, by positivity, by dsimp [C, N, P]; positivity, ?_⟩
  intro X _ d o e σ hσ hd p q hp hq hwp hwq j
  let Λ := jetBlockCoeff e j (m := m)
  let raw (r : X → ℝ) (a : JetIndex X n m) := Λ a.1 a.2.2 * rowProduct r a.2.1
  let coeff (r : X → ℝ) := groupCoeff jetIndexImage (raw r)
  refine ⟨coeff p, coeff q, ?_, ?_⟩
  · intro z hz
    have heval (r : X → ℝ) (hr : ∑ x, r x = 1) :
        spinWickEval (coeff r) z = spinHarmonicJet e σ r m z j := by
      unfold spinWickEval coeff
      rw [groupCoeff_eval]
      exact (jetExpansion (by omega) hl e hσ r hr z hz j).symm
    exact ⟨heval p hp, heval q hq⟩
  let E := ∑ x, Real.exp (η * d o x) * |p x - q x|
  let w := fun x => Real.exp (η * d o x)
  let pW := fun x => w x * p x
  let qW := fun x => w x * q x
  let W := fun (v : Fin m → X × Fin n) => Real.exp ((η / (m + 1)) * ∑ i, d o (v i).1)
  have hW (v) : 0 ≤ W v := (Real.exp_pos _).le
  have hweight (a : JetIndex X n m) :
      W (jetIndexImage a) ≤ rowProduct w a.2.1 := jetIndex_weight (d o) hd hη.le a
  have hrow (a : JetIndex X n m) : 0 ≤ rowProduct w a.2.1 :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hpW : ∑ x, |pW x| ≤ K := by
    simpa only [pW, w, abs_mul, abs_of_pos (Real.exp_pos _)] using hwp
  have hqW : ∑ x, |qW x| ≤ K := by
    simpa only [qW, w, abs_mul, abs_of_pos (Real.exp_pos _)] using hwq
  have hE : ∑ x, |pW x - qW x| = E := by
    simp only [pW, qW, w, E, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpow (c : OrderedFinpartition m) : (K + 1) ^ c.length ≤ P :=
    pow_le_pow_right₀ (by linarith) c.length_le
  have hmass (c : OrderedFinpartition m) : ∑ s : Fin c.length → X, |rowProduct pW s| ≤ P := by
    rw [rowProduct_mass]
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hpW.trans (by linarith)) _).trans (hpow c)
  have hdiff (c : OrderedFinpartition m) :
      ∑ s : Fin c.length → X, |rowProduct pW s - rowProduct qW s| ≤ P * E := by
    refine (rowProduct_diff c.length pW qW hK.le hpW hqW).trans ?_
    rw [hE]
    exact mul_le_mul_of_nonneg_right (hpow c) (by positivity)
  have hscale (a : JetIndex X n m) :
      |rowProduct p a.2.1| * W (jetIndexImage a) ≤ |rowProduct pW a.2.1| := by
    rw [show pW = fun x => w x * p x from rfl, rowProduct_scale, abs_mul,
      abs_of_nonneg (hrow a), mul_comm (rowProduct w a.2.1)]
    exact mul_le_mul_of_nonneg_left (hweight a) (abs_nonneg _)
  have hscaleDiff (a : JetIndex X n m) :
      |rowProduct p a.2.1 - rowProduct q a.2.1| * W (jetIndexImage a) ≤
        |rowProduct pW a.2.1 - rowProduct qW a.2.1| := by
    rw [show pW = fun x => w x * p x from rfl, show qW = fun x => w x * q x from rfl,
      rowProduct_scale, rowProduct_scale, ← mul_sub, abs_mul, abs_of_nonneg (hrow a),
      mul_comm (rowProduct w a.2.1)]
    exact mul_le_mul_of_nonneg_left (hweight a) (abs_nonneg _)
  constructor
  · change ∑ v, |coeff p v| * W v ≤ C
    calc
      _ ≤ ∑ a : JetIndex X n m, |raw p a| * W (jetIndexImage a) :=
        groupCoeff_bound _ _ W hW
      _ ≤ N * P := by
        simpa only [raw, N, mul_assoc, Function.comp_apply] using
          jetTerms_bound Λ hM.le (hΛ e j) (W ∘ jetIndexImage) (fun a => hW _)
            (fun _ => rowProduct p) (fun _ => rowProduct pW) hscale hmass
      _ ≤ C := by dsimp [C]; linarith
  · change ∑ v, |coeff p v - coeff q v| * W v ≤ C * E
    simp only [coeff, groupCoeff_sub]
    calc
      _ ≤ ∑ a : JetIndex X n m, |raw p a - raw q a| * W (jetIndexImage a) :=
        groupCoeff_bound _ _ W hW
      _ ≤ N * P * E := by
        simpa only [raw, N, mul_sub, mul_assoc, Function.comp_apply] using
          jetTerms_bound Λ hM.le (hΛ e j) (W ∘ jetIndexImage) (fun a => hW _)
            (fun _ s => rowProduct p s - rowProduct q s)
            (fun _ s => rowProduct pW s - rowProduct qW s) hscaleDiff hdiff
      _ ≤ C * E := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)

end

end SigmaModel

