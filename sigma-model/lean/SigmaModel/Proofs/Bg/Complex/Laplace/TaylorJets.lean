module

public import SigmaModel.Statements.Bg.Complex.TaylorJets
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Taylor remainders in spatial jet norm

`TaylorJets.proof` gives the remainder estimate used at L1899–L1934,
L2026–L2061, and L3472–L3487.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace SigmaModel.Bg

variable {E G V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private noncomputable def directional (v : E) (f : E → W) (x : E) : W :=
  fderiv ℝ f x v

private noncomputable def directions : List E → (E → W) → E → W
  | [], f => f
  | v :: vs, f => directional v (directions vs f)

private theorem directional_congr {f h : E → W} {x : E} (v : E)
    (he : f =ᶠ[𝓝 x] h) : directional v f x = directional v h x := by
  rw [directional, directional, he.fderiv_eq]

private theorem eventually_contDiffAt_nat {f : E → W} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ (n : ℕ) f x) : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ (n : ℕ) f z :=
  hf.eventually (by simp)

private theorem contDiffAt_directional {f : E → W} {x : E} {n : ℕ} (v : E)
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) :
    ContDiffAt ℝ (n : ℕ) (directional v f) x := by
  unfold directional
  exact (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem contDiffAt_directions {f : E → W} {x : E} (vs : List E) {n : ℕ}
    (hf : ContDiffAt ℝ (n + vs.length : ℕ) f x) :
    ContDiffAt ℝ (n : ℕ) (directions vs f) x := by
  induction vs generalizing n with
  | nil => simpa [directions] using hf
  | cons v vs ih =>
    exact contDiffAt_directional v (ih (n := n + 1) (by
      rw [show n + 1 + vs.length = n + (v :: vs).length by simp; omega]
      exact hf))

private theorem directions_ofFn {f : E → W} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ (n : ℕ) f x) (v : Fin n → E) :
    directions (List.ofFn v) f x = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero => simp [directions, iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [List.ofFn_succ]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.iteratedFDeriv_right (m := 1) (by simp [add_comm])).differentiableAt (by simp)
    rw [hd.iteratedFDeriv_succ_apply_left']
    apply directional_congr
    filter_upwards [eventually_contDiffAt_nat hf] with z hz
    exact ih (hz.of_le (by norm_cast; omega)) (Fin.tail v)

private theorem directional_affine {f : E → W} {x : G} (a : E) (L : G →L[ℝ] E) (v : G)
    (hf : DifferentiableAt ℝ f (a + L x)) :
    directional v (fun y => f (a + L y)) x = directional (L v) f (a + L x) := by
  have ha := (L.hasFDerivAt (x := x)).const_add a
  simpa [directional, Function.comp_def] using
    congrArg (fun D : G →L[ℝ] W => D v) (hf.hasFDerivAt.comp x ha).fderiv

private theorem directions_affine {f : E → W} {x : G} (a : E) (L : G →L[ℝ] E) (vs : List G)
    (hf : ContDiffAt ℝ (vs.length : ℕ) f (a + L x)) :
    directions vs (fun y => f (a + L y)) x = directions (vs.map L) f (a + L x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, directions]
    have hs : ContinuousAt (fun y => a + L y) x := by fun_prop
    have hNear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ((v :: vs).length : ℕ) f (a + L y) :=
      hs.eventually (eventually_contDiffAt_nat hf)
    have he : directions vs (fun y => f (a + L y)) =ᶠ[𝓝 x]
        fun y => directions (vs.map L) f (a + L y) := by
      filter_upwards [hNear] with y hy
      exact ih (hy.of_le (by simp [List.length_cons]))
    rw [directional_congr v he]
    apply directional_affine
    exact (contDiffAt_directions (vs.map L) (n := 1) (by
      simpa [Nat.add_comm] using hf)).differentiableAt (by simp)

private theorem iteratedFDeriv_affine {f : E → W} {x : G} {n : ℕ} (a : E) (L : G →L[ℝ] E)
    (hf : ContDiffAt ℝ (n : ℕ) f (a + L x)) :
    iteratedFDeriv ℝ n (fun y => f (a + L y)) x =
      (iteratedFDeriv ℝ n f (a + L x)).compContinuousLinearMap (fun _ => L) := by
  have ha : ContDiffAt ℝ (n : ℕ) (fun y => a + L y) x := by fun_prop
  ext v
  change iteratedFDeriv ℝ n (f ∘ fun y => a + L y) x v =
    iteratedFDeriv ℝ n f (a + L x) fun i => L (v i)
  rw [← directions_ofFn (hf.comp x ha), ← directions_ofFn hf]
  simpa only [List.map_ofFn, Function.comp_def] using
    directions_affine a L (List.ofFn v) (by simpa using hf)

/-- Adjacent directional derivatives commute by symmetry of the second real derivative. -/
private theorem directional_swap {f : E → W} {x : E} (v w : E) (hf : ContDiffAt ℝ 2 f x) :
    directional v (directional w f) x = directional w (directional v f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have he (u q : E) : directional u (directional q f) x = fderiv ℝ (fderiv ℝ f) x u q := by
    change (fderiv ℝ (fun y => fderiv ℝ f y q) x) u = _
    rw [fderiv_clm_apply hd (differentiableAt_const q)]
    simp
  rw [he v w, he w v]
  exact (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq v w

private theorem directional_directions_commute {f : E → W} {x : E} (v : E) (vs : List E)
    (hf : ContDiffAt ℝ (vs.length + 1 : ℕ) f x) :
    directional v (directions vs f) x = directions vs (directional v f) x := by
  induction vs generalizing x with
  | nil => rfl
  | cons w ws ih =>
    simp only [directions]
    have hs : ContDiffAt ℝ 2 (directions ws f) x :=
      contDiffAt_directions (n := 2) ws (by
        rw [show 2 + ws.length = (w :: ws).length + 1 by simp; omega]
        exact hf)
    rw [directional_swap v w hs]
    apply directional_congr
    filter_upwards [eventually_contDiffAt_nat hf] with y hy
    exact ih (hy.of_le (by norm_cast; simp))

private theorem directions_commute {f : E → W} {x : E} (vs ws : List E)
    (hf : ContDiffAt ℝ (vs.length + ws.length : ℕ) f x) :
    directions vs (directions ws f) x = directions ws (directions vs f) x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [directions]
    calc
      _ = directional v (directions ws (directions vs f)) x := by
        apply directional_congr
        filter_upwards [eventually_contDiffAt_nat hf] with y hy
        exact ih (hy.of_le (by norm_cast; simp))
      _ = _ := directional_directions_commute v ws
        (contDiffAt_directions (n := ws.length + 1) vs (by
          rw [show ws.length + 1 + vs.length = (v :: vs).length + ws.length by simp; omega]
          exact hf))

private noncomputable def spatialJet (F : ℝ → V → W) (j : ℕ) (x : V) (t : ℝ) :=
  iteratedFDeriv ℝ j (F t) x

private noncomputable def timeDirections (V : Type*) [Zero V] (k : ℕ) : List (ℝ × V) :=
  List.ofFn (fun _ : Fin k => (1, 0))

private theorem timePartial_eq_directions {F : ℝ → V → W} {k : ℕ} {t : ℝ} {x : V}
    (hf : ContDiffAt ℝ (k : ℕ) (Function.uncurry F) (t, x)) :
    iteratedDeriv k (fun s => F s x) t =
      directions (timeDirections V k) (Function.uncurry F) (t, x) := by
  let L := ContinuousLinearMap.inl ℝ ℝ V
  have he := iteratedFDeriv_affine (f := Function.uncurry F) (x := t) (0, x) L
    (by simpa [L] using hf)
  simp only [L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero,
    Function.uncurry] at he
  rw [iteratedDeriv_eq_iteratedFDeriv, he]
  exact (directions_ofFn hf _).symm

private theorem spatialJet_eq_joint {F : ℝ → V → W} {j : ℕ} {t : ℝ} {x : V}
    (hf : ContDiffAt ℝ (j : ℕ) (Function.uncurry F) (t, x)) :
    spatialJet F j x t =
      (iteratedFDeriv ℝ j (Function.uncurry F) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ V) := by
  let L := ContinuousLinearMap.inr ℝ ℝ V
  simpa [spatialJet, L, Function.uncurry] using
    (iteratedFDeriv_affine (f := Function.uncurry F) (x := x) (t, 0) L (by simpa [L] using hf))

private theorem contDiffAt_spatialJet {F : ℝ → V → W} {k j : ℕ} {t : ℝ} {x : V}
    (hf : ContDiffAt ℝ (k + j : ℕ) (Function.uncurry F) (t, x)) :
    ContDiffAt ℝ (k : ℕ) (spatialJet F j x) t := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := W)
    (fun _ : Fin j => ContinuousLinearMap.inr ℝ ℝ V)
  have ha : ContDiffAt ℝ (k : ℕ) (fun s : ℝ => (s, x)) t := by fun_prop
  have hd : ContDiffAt ℝ (k : ℕ)
      (fun s => L (iteratedFDeriv ℝ j (Function.uncurry F) (s, x))) t :=
    L.contDiff.contDiffAt.comp t ((hf.iteratedFDeriv_right (by simp)).comp t ha)
  apply hd.congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.eventually (eventually_contDiffAt_nat hf)] with s hs
  exact spatialJet_eq_joint (hs.of_le (by norm_cast; omega))

private theorem spatialJet_apply_eq_directions {F : ℝ → V → W} {j : ℕ} {t : ℝ} {x : V}
    (hf : ContDiffAt ℝ (j : ℕ) (Function.uncurry F) (t, x)) (v : Fin j → V) :
    spatialJet F j x t v =
      directions (List.ofFn fun i => ((0 : ℝ), v i)) (Function.uncurry F) (t, x) := by
  rw [spatialJet_eq_joint hf]
  exact (directions_ofFn hf _).symm

/-- Parameter and spatial derivatives commute through the finite joint smoothness order. -/
private theorem spatialJet_deriv_commute {F : ℝ → V → W} {k j : ℕ} {t : ℝ} {x : V}
    (hf : ContDiffAt ℝ (k + j : ℕ) (Function.uncurry F) (t, x)) :
    iteratedDeriv k (spatialJet F j x) t =
      iteratedFDeriv ℝ j (fun y => iteratedDeriv k (fun s => F s y) t) x := by
  ext v
  let vs := timeDirections V k
  let ws := List.ofFn fun i => ((0 : ℝ), v i)
  let J := Function.uncurry F
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) W v
  have ha : ContinuousAt (fun s : ℝ => (s, x)) t := by fun_prop
  have hb : ContinuousAt (fun y : V => (t, y)) x := by fun_prop
  have h1 : (A ∘ spatialJet F j x) =ᶠ[𝓝 t] fun s => directions ws J (s, x) := by
    filter_upwards [ha.eventually (eventually_contDiffAt_nat hf)] with s hs
    exact spatialJet_apply_eq_directions (hs.of_le (by norm_cast; omega)) v
  have h2 : (fun y => iteratedDeriv k (fun s => F s y) t) =ᶠ[𝓝 x]
      fun y => directions vs J (t, y) := by
    filter_upwards [hb.eventually (eventually_contDiffAt_nat hf)] with y hy
    exact timePartial_eq_directions (hy.of_le (by norm_cast; omega))
  have hEval : iteratedDeriv k (spatialJet F j x) t v =
      iteratedDeriv k (A ∘ spatialJet F j x) t := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [A.iteratedFDeriv_comp_left (contDiffAt_spatialJet hf) le_rfl]
    rfl
  rw [hEval, (h1.iteratedDeriv k).eq_of_nhds, (h2.iteratedFDeriv ℝ j).eq_of_nhds]
  have hTime : ContDiffAt ℝ (k : ℕ) (directions ws J) (t, x) :=
    contDiffAt_directions ws (by simpa [ws] using hf)
  have hSpace : ContDiffAt ℝ (j : ℕ) (directions vs J) (t, x) :=
    contDiffAt_directions vs (by simpa [vs, timeDirections, Nat.add_comm] using hf)
  change iteratedDeriv k (fun s => directions ws J (s, x)) t =
    spatialJet (fun s y => directions vs J (s, y)) j x t v
  rw [timePartial_eq_directions (F := fun s y => directions ws J (s, y)) hTime,
    spatialJet_apply_eq_directions (F := fun s y => directions vs J (s, y)) hSpace v]
  exact directions_commute vs ws (by simpa [vs, ws, timeDirections] using hf)

private noncomputable def taylorKernel (n : ℕ) (g t : ℝ) : ℝ :=
  (g - t) ^ n / (n.factorial : ℝ)

private theorem continuous_taylorKernel (n : ℕ) (g : ℝ) :
    Continuous (taylorKernel n g) := by
  unfold taylorKernel
  fun_prop

private theorem taylorKernel_nonneg {n : ℕ} {g t : ℝ} (ht : t ≤ g) :
    0 ≤ taylorKernel n g t :=
  div_nonneg (pow_nonneg (sub_nonneg.mpr ht) _) (by positivity)

private theorem integral_taylorKernel (n : ℕ) (g : ℝ) :
    (∫ t in (0 : ℝ)..g, taylorKernel n g t) = g ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  unfold taylorKernel
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n) g, sub_self, sub_zero,
    integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

private theorem taylor_integral_at [CompleteSpace W] {f : ℝ → W} {g : ℝ} {n : ℕ}
    (hg : 0 < g) (hf : ∀ t ∈ Icc 0 g, ContDiffAt ℝ (n + 1 : ℕ) f t) :
    f g - ∑ k ∈ Finset.range (n + 1),
        (g ^ k / (k.factorial : ℝ)) • iteratedDeriv k f 0 =
      ∫ t in (0 : ℝ)..g, taylorKernel n g t • iteratedDeriv (n + 1) f t := by
  have hs : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc 0 g) := by
    rw [uIcc_of_le hg.le]
    exact fun t ht => (hf t ht).contDiffWithinAt
  have h := taylor_integral_remainder hs
  rw [uIcc_of_le hg.le, taylor_within_apply] at h
  have hu := uniqueDiffOn_Icc hg
  have hzero : (0 : ℝ) ∈ Icc 0 g := left_mem_Icc.mpr hg.le
  have hcoeff :
      (∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (g - 0) ^ k) • iteratedDerivWithin k f (Icc 0 g) 0) =
        ∑ k ∈ Finset.range (n + 1), (g ^ k / (k.factorial : ℝ)) • iteratedDeriv k f 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n + 1 := (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf 0 hzero).of_le (by exact_mod_cast hk')) hzero,
      sub_zero, div_eq_inv_mul]
  rw [← hcoeff, h]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hg.le]
  intro t ht
  simp only [taylorKernel, iteratedDerivWithin_eq_iteratedDeriv hu (hf t ht) ht]

private theorem continuousOn_timeDerivative {f : ℝ → W} {g : ℝ} {n : ℕ}
    (hf : ∀ t ∈ Icc 0 g, ContDiffAt ℝ (n : ℕ) f t) :
    ContinuousOn (iteratedDeriv n f) (Icc 0 g) := by
  intro t ht
  have hd : ContinuousAt (iteratedFDeriv ℝ n f) t :=
    ((hf t ht).iteratedFDeriv_right (m := 0) (by simp)).continuousAt
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) W
    (fun _ => 1)).continuous.continuousAt.comp hd).continuousWithinAt

private theorem contDiffAt_timePartial {F : ℝ → V → W} {k j : ℕ} {t : ℝ} {x : V}
    (hf : ContDiffAt ℝ (k + j : ℕ) (Function.uncurry F) (t, x)) :
    ContDiffAt ℝ (j : ℕ) (fun y => iteratedDeriv k (fun s => F s y) t) x := by
  have ha : ContDiffAt ℝ (j : ℕ) (fun y : V => (t, y)) x := by fun_prop
  have hd : ContDiffAt ℝ (j : ℕ) (directions (timeDirections V k) (Function.uncurry F)) (t, x) :=
    contDiffAt_directions _ (by simpa [timeDirections, Nat.add_comm] using hf)
  apply (hd.comp x ha).congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.eventually (eventually_contDiffAt_nat hf)] with y hy
  exact timePartial_eq_directions (hy.of_le (by norm_cast; omega))

private theorem spatialJet_taylorRemainder [CompleteSpace W] {F : ℝ → V → W}
    {n j : ℕ} {g : ℝ} {x : V} (hg : 0 < g)
    (hf : ∀ t ∈ Icc 0 g, ContDiffAt ℝ (n + 1 + j : ℕ) (Function.uncurry F) (t, x)) :
    iteratedFDeriv ℝ j (fun y => F g y - ∑ k ∈ Finset.range (n + 1),
        (g ^ k / (k.factorial : ℝ)) • iteratedDeriv k (fun s => F s y) 0) x =
      ∫ t in (0 : ℝ)..g, taylorKernel n g t • iteratedDeriv (n + 1) (spatialJet F j x) t := by
  have h₀ := hf 0 (left_mem_Icc.mpr hg.le)
  have h₁ := hf g (right_mem_Icc.mpr hg.le)
  have hs (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ContDiffAt ℝ (j : ℕ) (fun y => iteratedDeriv k (fun s => F s y) 0) x :=
    contDiffAt_timePartial (h₀.of_le (by norm_cast; have := Finset.mem_range.mp hk; omega))
  have hg' : ContDiffAt ℝ (j : ℕ) (F g) x := by
    have hprod : ContDiffAt ℝ (j : ℕ) (fun y : V => (g, y)) x := by fun_prop
    exact (h₁.of_le (by norm_cast; omega)).comp x hprod
  have hpoly (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ContDiffAt ℝ (j : ℕ)
        (fun y => (g ^ k / (k.factorial : ℝ)) • iteratedDeriv k (fun s => F s y) 0) x :=
    (hs k hk).const_smul _
  change iteratedFDeriv ℝ j (F g - fun y => ∑ k ∈ Finset.range (n + 1),
    (g ^ k / (k.factorial : ℝ)) • iteratedDeriv k (fun s => F s y) 0) x = _
  rw [iteratedFDeriv_sub_apply hg' (ContDiffAt.sum hpoly), iteratedFDeriv_fun_sum_apply hpoly]
  rw [← taylor_integral_at hg (fun t ht => contDiffAt_spatialJet (hf t ht))]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedFDeriv_const_smul_apply' (hs k hk),
    spatialJet_deriv_commute (h₀.of_le (by norm_cast; have := Finset.mem_range.mp hk; omega))]

private theorem taylor_remainder_at_zero {V₀ : Type*} (F : ℝ → V₀ → W) (n : ℕ) :
    (fun y => F 0 y - ∑ k ∈ Finset.range (n + 1),
      ((0 : ℝ) ^ k / (k.factorial : ℝ)) • iteratedDeriv k (fun s => F s y) 0) = 0 := by
  funext y
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [iteratedDeriv_zero]
  · intro k _ hk
    simp [zero_pow hk]

private theorem weighted_taylor_remainder [CompleteSpace W] (F : ℝ → V → W) (n r : ℕ)
    (g : ℝ) (x : V) (B : ℝ) (hg : 0 < g)
    (hf : ∀ t ∈ Icc 0 g, ContDiffAt ℝ (n + 1 + r : ℕ) (Function.uncurry F) (t, x))
    (hB : ∀ t ∈ Icc 0 g,
      jetNorm r (fun y => iteratedDeriv (n + 1) (fun u => F u y) t) x ≤ B) :
    jetNorm r (fun y => F g y - ∑ k ∈ Finset.range (n + 1),
        (g ^ k / (k.factorial : ℝ)) • iteratedDeriv k (fun u => F u y) 0) x ≤
      B * g ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let w (j : ℕ) : ℝ := (j.factorial : ℝ)⁻¹
  let D (j : ℕ) (t : ℝ) := iteratedDeriv (n + 1) (spatialJet F j x) t
  let K := taylorKernel n g
  have hSmooth (j : ℕ) (hj : j ∈ Finset.range (r + 1)) (t : ℝ) (ht : t ∈ Icc 0 g) :
      ContDiffAt ℝ (n + 1 + j : ℕ) (Function.uncurry F) (t, x) :=
    (hf t ht).of_le (by norm_cast; have := Finset.mem_range.mp hj; omega)
  have hD (j : ℕ) (hj : j ∈ Finset.range (r + 1)) : ContinuousOn (D j) (Icc 0 g) :=
    continuousOn_timeDerivative fun t ht => contDiffAt_spatialJet (hSmooth j hj t ht)
  have hKw (j : ℕ) (hj : j ∈ Finset.range (r + 1)) :
      IntervalIntegrable (fun t => K t * ‖D j t‖) volume 0 g := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hg.le]
    exact (continuous_taylorKernel n g).continuousOn.mul (hD j hj).norm
  have hPoint (t : ℝ) (ht : t ∈ Icc 0 g) : (∑ j ∈ Finset.range (r + 1), w j * ‖D j t‖) ≤ B := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (hB t ht)
    dsimp only [D, w]
    rw [spatialJet_deriv_commute (hSmooth j hj t ht)]
  have hnorm (j : ℕ) (hj : j ∈ Finset.range (r + 1)) :
      ‖∫ t in (0 : ℝ)..g, K t • D j t‖ ≤ ∫ t in (0 : ℝ)..g, K t * ‖D j t‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hg.le
      (ae_of_all _ fun t ht => ?_) (hKw j hj)
    rw [norm_smul, Real.norm_of_nonneg (taylorKernel_nonneg ht.2)]
  have hsum :
      (∑ j ∈ Finset.range (r + 1), w j * ∫ t in (0 : ℝ)..g, K t * ‖D j t‖) =
        ∫ t in (0 : ℝ)..g, K t * ∑ j ∈ Finset.range (r + 1), w j * ‖D j t‖ := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun j hj => (hKw j hj).const_mul (w j))]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hconst : IntervalIntegrable (fun t => B * K t) volume 0 g :=
    ((continuous_taylorKernel n g).const_mul B).intervalIntegrable _ _
  have hsumInt : IntervalIntegrable
      (fun t => K t * ∑ j ∈ Finset.range (r + 1), w j * ‖D j t‖) volume 0 g := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hg.le]
    exact (continuous_taylorKernel n g).continuousOn.mul
      (continuousOn_finsetSum _ fun j hj => continuousOn_const.mul (hD j hj).norm)
  unfold jetNorm jetNormOver
  calc
    _ ≤ ∑ j ∈ Finset.range (r + 1), w j * ∫ t in (0 : ℝ)..g, K t * ‖D j t‖ := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [spatialJet_taylorRemainder hg (hSmooth j hj)]
      exact mul_le_mul_of_nonneg_left (hnorm j hj) (by
        change 0 ≤ (j.factorial : ℝ)⁻¹
        positivity)
    _ = ∫ t in (0 : ℝ)..g, K t * ∑ j ∈ Finset.range (r + 1), w j * ‖D j t‖ := hsum
    _ ≤ ∫ t in (0 : ℝ)..g, B * K t := by
      refine intervalIntegral.integral_mono_on hg.le hsumInt hconst fun t ht => ?_
      calc
        _ ≤ K t * B := mul_le_mul_of_nonneg_left (hPoint t ht) (taylorKernel_nonneg ht.2)
        _ = B * K t := mul_comm _ _
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_taylorKernel]
      ring

theorem TaylorJets.proof : TaylorJets.Stmt := by
  intro V W _ _ _ _ _ F p r g x B hp hg _ hf hB
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  change jetNorm r (fun y => F g y - ∑ k ∈ Finset.range (n + 1),
    (g ^ k / (k.factorial : ℝ)) • iteratedDeriv k (fun u => F u y) 0) x ≤
      B * g ^ (n + 1) / ((n + 1).factorial : ℝ)
  rcases hg.eq_or_lt with rfl | hg
  · rw [taylor_remainder_at_zero]
    simp [jetNormOver]
  · exact weighted_taylor_remainder F n r g x B hg hf hB

end SigmaModel.Bg
