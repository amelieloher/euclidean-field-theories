module

public import SigmaModel.Statements.Stable.Lines
import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Real longitudinal roots imply rotor stability

`RotorAxisStable.Stmt`, L6406 and L6412–L6415. The proof deforms the leading
part on a complex line. A disk parametrizes the upper half-plane and keeps
the point at infinity in the compact boundary.
-/

public section

open Filter Set Metric Topology MvPolynomial

namespace SigmaModel

private theorem disk_limit_ne {T : Type*} [TopologicalSpace T]
    {F : T → ℂ → ℂ} (hc : Continuous (Function.uncurry F))
    (hd : ∀ t, Differentiable ℂ (F t)) {t : T} {l : Filter T} [l.NeBot]
    (ht : Tendsto id l (𝓝 t)) (hnz : ∃ w, F t w ≠ 0)
    (he : ∀ᶠ s in l, ∀ w ∈ ball (0 : ℂ) 1, F s w ≠ 0) :
    ∀ w ∈ ball (0 : ℂ) 1, F t w ≠ 0 := by
  let G (s : T) : C(ℂ, ℂ) := ⟨F s, (hd s).continuous⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ hc
  have hlim : TendstoLocallyUniformly F (F t) l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ((hG.tendsto t).comp ht)
  exact Bg.Hurwitz.proof _ isOpen_ball _ _ hd hlim he hnz

private theorem disk_deformation {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {F : T → ℂ → ℂ} (hc : Continuous (Function.uncurry F))
    (hd : ∀ t, Differentiable ℂ (F t))
    (hb : ∀ t, ∀ w ∈ sphere (0 : ℂ) 1, F t w ≠ 0)
    {t₀ : T} (h₀ : ∀ w ∈ closedBall (0 : ℂ) 1, F t₀ w ≠ 0) :
    ∀ t, ∀ w ∈ closedBall (0 : ℂ) 1, F t w ≠ 0 := by
  let good : Set T := {t | ∀ w ∈ closedBall (0 : ℂ) 1, F t w ≠ 0}
  have hopen : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    let U : Set (T × ℂ) := {p | F p.1 p.2 ≠ 0}
    have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hc
    have hsub : {t} ×ˢ closedBall (0 : ℂ) 1 ⊆ U := by
      rintro ⟨s, w⟩ ⟨hs, hw⟩
      obtain rfl := mem_singleton_iff.mp hs
      exact ht w hw
    obtain ⟨A, B, hA, _, htA, hB, hAB⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hU hsub
    refine mem_of_superset (hA.mem_nhds (htA (by simp))) fun s hs w hw => ?_
    have hmem : (s, w) ∈ A ×ˢ B := ⟨hs, hB hw⟩
    exact hAB hmem
  have hclosed : IsClosed good := by
    apply isClosed_of_closure_subset
    intro t ht
    have : (𝓝[good] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
    have hb' (s : T) : F s 1 ≠ 0 := hb s 1 (by simp)
    have he : ∀ᶠ s in 𝓝[good] t, ∀ w ∈ ball (0 : ℂ) 1, F s w ≠ 0 :=
      eventually_mem_nhdsWithin.mono fun _ hs w hw => hs w (ball_subset_closedBall hw)
    have h := disk_limit_ne hc hd (tendsto_id.mono_left nhdsWithin_le_nhds) ⟨1, hb' t⟩ he
    intro w hw
    rcases lt_or_eq_of_le (mem_closedBall.mp hw) with hlt | heq
    · exact h w (mem_ball.mpr hlt)
    · exact hb t w (mem_sphere.mpr heq)
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h₀⟩
  intro t
  change t ∈ good
  rw [hall]
  exact mem_univ t

private theorem aeval_scale {σ : Type*} {p : MvPolynomial σ ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) (a : ℂ) (x : σ → ℂ) :
    aeval (fun j => a * x j) p = a ^ k * aeval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_def, eval₂_monomial]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk := hp (mem_support_iff.mp hm)
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change (Finsupp.weight (fun _ : σ => (1 : ℕ))) m = k at hmk
  rw [← Finsupp.degree_eq_weight_one] at hmk
  change (∑ j ∈ m.support, m j) = k at hmk
  rw [hmk]
  ring

private theorem cayley_im (w : ℂ) :
    (Complex.I * (1 + w) / (1 - w)).im = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
  rw [Complex.div_im, Complex.sq_norm, ← sub_div]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private theorem aeval_lorentzTop {V : Type*} [Fintype V] {d : ℕ} (N : V → ℕ)
    (v : V × Fin (d + 1) → ℂ) :
    aeval v (rotorTop N) = ∏ i, lorentzSquare (fun a => v (i, a)) ^ N i := by
  simp only [rotorTop, lorentzSquare, lorentzPair, map_prod, map_pow, map_sub, map_mul,
    map_sum, aeval_X]

private theorem lorentz_factor {d : ℕ} (v : Fin (d + 1) → ℝ) {r : ℝ}
    (hr : r ^ 2 = ∑ a : Fin d, v a.succ ^ 2) (s b : ℂ) :
    lorentzSquare (fun a => s * (v a : ℂ) + b * (if a = 0 then 1 else 0)) =
      (s * ((v 0 - r : ℝ) : ℂ) + b) * (s * ((v 0 + r : ℝ) : ℂ) + b) := by
  have hsum : ∑ a : Fin d, (v a.succ : ℂ) ^ 2 = (r : ℂ) ^ 2 := by
    exact_mod_cast hr.symm
  simp only [lorentzSquare, lorentzPair, ite_true, mul_one, Fin.succ_ne_zero, ite_false,
    mul_zero, add_zero, ← sq, mul_pow, ← Finset.mul_sum, hsum,
    Complex.ofReal_sub, Complex.ofReal_add]
  ring

private theorem top_line_ne {V : Type*} [Fintype V] {d : ℕ}
    (N : V → ℕ) (y : V × Fin (d + 1) → ℝ)
    (hy : ∀ i : V, 0 < y (i, 0) ∧ ∑ a : Fin d, y (i, a.succ) ^ 2 < y (i, 0) ^ 2)
    (s b : ℂ) (hn : ∀ a : ℝ, 0 < a → s * (a : ℂ) + b ≠ 0) :
    aeval (fun j => s * (y j : ℂ) + b * (rotorAxis V d j : ℂ)) (rotorTop N) ≠ 0 := by
  rw [aeval_lorentzTop]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  let r := Real.sqrt (∑ a : Fin d, y (i, a.succ) ^ 2)
  have hr : r ^ 2 = ∑ a : Fin d, y (i, a.succ) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlt : r < y (i, 0) := by
    have h := (hy i).2
    have hp := (hy i).1
    have hn' : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith
  have hab : ∀ a : Fin (d + 1),
      (rotorAxis V d (i, a) : ℂ) = if a = 0 then 1 else 0 := by
    intro a
    by_cases ha : a = 0 <;> simp [rotorAxis, ha]
  simp only [hab]
  rw [lorentz_factor (fun a => y (i, a)) hr]
  exact mul_ne_zero (hn _ (sub_pos.mpr hlt))
    (hn _ (add_pos_of_pos_of_nonneg (hy i).1 (Real.sqrt_nonneg _)))

private theorem continuous_eval_family {σ T : Type*} [TopologicalSpace T]
    {f : T → σ → ℂ} (hf : ∀ j, Continuous fun t => f t j) (p : MvPolynomial σ ℝ) :
    Continuous fun t => aeval (f t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using continuous_const (y := (algebraMap ℝ ℂ) a)
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, aeval_X] using hp.fun_mul (hf i)

private theorem differentiable_eval_family {σ : Type*}
    {f : ℂ → σ → ℂ} (hf : ∀ j, Differentiable ℂ fun t => f t j)
    (p : MvPolynomial σ ℝ) : Differentiable ℂ fun t => aeval (f t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, aeval_X] using hp.fun_mul (hf i)

private def diskField {σ : Type*} (x y E : σ → ℝ) (t : ℝ) (w : ℂ) (j : σ) : ℂ :=
  (1 - w) * ((t : ℂ) * (x j : ℂ) + (Complex.I * (1 - (t : ℂ))) * (E j : ℂ)) +
    (Complex.I * (1 + w)) * (y j : ℂ)

private noncomputable def diskPoly {σ : Type*} (p : MvPolynomial σ ℝ)
    (x y E : σ → ℝ) (t : ℝ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (p.totalDegree + 1), ((t : ℂ) * (1 - w)) ^ (p.totalDegree - k) *
    aeval (diskField x y E t w) (homogeneousComponent k p)

private theorem diskPoly_continuous {σ : Type*} (p : MvPolynomial σ ℝ) (x y E : σ → ℝ) :
    Continuous (Function.uncurry (diskPoly p x y E)) := by
  unfold Function.uncurry diskPoly
  refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ ?_
  · fun_prop
  · exact continuous_eval_family (fun j => by unfold diskField; fun_prop) _

private theorem diskPoly_differentiable {σ : Type*} (p : MvPolynomial σ ℝ)
    (x y E : σ → ℝ) (t : ℝ) : Differentiable ℂ (diskPoly p x y E t) := by
  unfold diskPoly
  refine Differentiable.fun_sum fun k _ => Differentiable.fun_mul ?_ ?_
  · fun_prop
  · exact differentiable_eval_family (fun j => by unfold diskField; fun_prop) _

private theorem diskPoly_top {σ : Type*} (p : MvPolynomial σ ℝ)
    (x y E : σ → ℝ) (t : ℝ) (w : ℂ) (h : (t : ℂ) * (1 - w) = 0) :
    diskPoly p x y E t w =
      aeval (diskField x y E t w) (homogeneousComponent p.totalDegree p) := by
  unfold diskPoly
  rw [Finset.sum_eq_single p.totalDegree]
  · simp
  · intro k hk hne
    have hk' := Finset.mem_range.mp hk
    simp [h, zero_pow (show p.totalDegree - k ≠ 0 by omega)]
  · simp

private theorem diskPoly_scaled {σ : Type*} (p : MvPolynomial σ ℝ)
    (x y E : σ → ℝ) (t : ℝ) (w : ℂ) {z : σ → ℂ}
    (h : diskField x y E t w = fun j => ((t : ℂ) * (1 - w)) * z j) :
    diskPoly p x y E t w = ((t : ℂ) * (1 - w)) ^ p.totalDegree * aeval z p := by
  let b := (t : ℂ) * (1 - w)
  calc
    diskPoly p x y E t w = ∑ k ∈ Finset.range (p.totalDegree + 1),
        b ^ p.totalDegree * aeval z (homogeneousComponent k p) := by
      unfold diskPoly
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [h, aeval_scale (homogeneousComponent_isHomogeneous k p), ← mul_assoc, ← pow_add]
      congr 2
      omega
    _ = b ^ p.totalDegree * aeval z p := by
      rw [← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]

private theorem diskPoly_line {σ : Type*} (p : MvPolynomial σ ℝ)
    (x y E : σ → ℝ) {t : ℝ} {w : ℂ} (ht : t ≠ 0) (hw : w ≠ 1) :
    let s := Complex.I * (1 + w) / (1 - w)
    diskPoly p x y E t w = ((t : ℂ) * (1 - w)) ^ p.totalDegree *
      aeval (fun j => (x j : ℂ) + (s / (t : ℂ)) * (y j : ℂ) +
        (Complex.I * (1 - (t : ℂ)) / (t : ℂ)) * (E j : ℂ)) p := by
  dsimp only
  apply diskPoly_scaled
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hwc : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr hw.symm
  funext j
  unfold diskField
  field_simp
  ring

private theorem rotor_disk_at_one {V : Type*} [Fintype V] {d : ℕ}
    {p : RotorPoly V d} {N : V → ℕ} {c : ℝ}
    (hc : c ≠ 0) (htop : homogeneousComponent p.totalDegree p = c • rotorTop N)
    (x y : V × Fin (d + 1) → ℝ)
    (hy : ∀ i : V, 0 < y (i, 0) ∧ ∑ a : Fin d, y (i, a.succ) ^ 2 < y (i, 0) ^ 2)
    (t : ℝ) : diskPoly p x y (rotorAxis V d) t 1 ≠ 0 := by
  rw [diskPoly_top _ _ _ _ _ _ (by simp), htop, ← C_mul', map_mul, aeval_C]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) ?_
  have hf : diskField x y (rotorAxis V d) t 1 =
      fun j => (Complex.I * (1 + 1)) * (y j : ℂ) + 0 * (rotorAxis V d j : ℂ) := by
    funext j
    simp [diskField]
  rw [hf]
  refine top_line_ne N y hy _ _ fun a ha => ?_
  have h₂ : (1 : ℂ) + 1 ≠ 0 := by norm_num
  simpa only [zero_add, zero_mul, add_zero] using
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero h₂) (Complex.ofReal_ne_zero.mpr ha.ne')

private theorem rotor_disk_initial {V : Type*} [Fintype V] {d : ℕ}
    {p : RotorPoly V d} {N : V → ℕ} {c : ℝ}
    (hc : c ≠ 0) (htop : homogeneousComponent p.totalDegree p = c • rotorTop N)
    (x y : V × Fin (d + 1) → ℝ)
    (hy : ∀ i : V, 0 < y (i, 0) ∧ ∑ a : Fin d, y (i, a.succ) ^ 2 < y (i, 0) ^ 2) :
    ∀ w ∈ closedBall (0 : ℂ) 1, diskPoly p x y (rotorAxis V d) 0 w ≠ 0 := by
  intro w hw
  by_cases h : w = 1
  · subst w
    exact rotor_disk_at_one hc htop x y hy 0
  let s := Complex.I * (1 + w) / (1 - w)
  have hs : 0 ≤ s.im := by
    change 0 ≤ (Complex.I * (1 + w) / (1 - w)).im
    rw [cayley_im]
    have hnorm : ‖w‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hw
    exact div_nonneg (by nlinarith [norm_nonneg w]) (Complex.normSq_nonneg _)
  have hwc : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hf : diskField x y (rotorAxis V d) 0 w =
      fun j => (1 - w) * (s * (y j : ℂ) + Complex.I * (rotorAxis V d j : ℂ)) := by
    funext j
    simp only [diskField, Complex.ofReal_zero, zero_mul, zero_add, sub_zero]
    dsimp [s]
    field_simp
    ring
  rw [diskPoly_top _ _ _ _ _ _ (by simp), hf,
    aeval_scale (homogeneousComponent_isHomogeneous _ _), htop, ← C_mul', map_mul, aeval_C]
  refine mul_ne_zero (pow_ne_zero _ hwc) <| mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) ?_
  refine top_line_ne N y hy s Complex.I fun a ha hzero => ?_
  have hi := congrArg Complex.im hzero
  simp [Complex.mul_im, Complex.add_im] at hi
  nlinarith [mul_nonneg hs ha.le]

private theorem rotor_disk_boundary {V : Type*} [Fintype V] {d : ℕ}
    {p : RotorPoly V d} {N : V → ℕ} {c : ℝ}
    (hc : c ≠ 0) (htop : homogeneousComponent p.totalDegree p = c • rotorTop N)
    (hp : p.RealAxisRoots) (x y : V × Fin (d + 1) → ℝ)
    (hy : ∀ i : V, 0 < y (i, 0) ∧ ∑ a : Fin d, y (i, a.succ) ^ 2 < y (i, 0) ^ 2)
    {t : ℝ} (ht : t < 1) :
    ∀ w ∈ sphere (0 : ℂ) 1, diskPoly p x y (rotorAxis V d) t w ≠ 0 := by
  intro w hw
  by_cases ht₀ : t = 0
  · subst t
    exact rotor_disk_initial hc htop x y hy w (sphere_subset_closedBall hw)
  by_cases hw₁ : w = 1
  · subst w
    exact rotor_disk_at_one hc htop x y hy t
  rw [diskPoly_line _ _ _ _ ht₀ hw₁]
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht₀)
    (sub_ne_zero.mpr (Ne.symm hw₁)))) ?_
  let s := Complex.I * (1 + w) / (1 - w) / (t : ℂ)
  have hnorm : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
  have hs : s.im = 0 := by
    change (Complex.I * (1 + w) / (1 - w) / (t : ℂ)).im = 0
    rw [Complex.div_ofReal_im, cayley_im, hnorm]
    simp
  have hre : (s.re : ℂ) = s := Complex.ext (by simp) (by simpa using hs.symm)
  let v (j : V × Fin (d + 1)) := x j + s.re * y j
  let u := Complex.I * (1 - (t : ℂ)) / (t : ℂ)
  have heq : (fun j => (v j : ℂ) + u * (rotorAxis V d j : ℂ)) =
      fun j => (x j : ℂ) + s * (y j : ℂ) + u * (rotorAxis V d j : ℂ) := by
    funext j
    simp only [v, Complex.ofReal_add, Complex.ofReal_mul, hre]
  change aeval (fun j => (x j : ℂ) + s * (y j : ℂ) + u * (rotorAxis V d j : ℂ)) p ≠ 0
  rw [← heq]
  intro hz
  have hu := hp v u hz
  have hui : u.im = (1 - t) / t := by
    simp [u, Complex.div_ofReal_im, Complex.mul_im, Complex.sub_re]
  rw [hui] at hu
  exact div_ne_zero (sub_ne_zero.mpr ht.ne') ht₀ hu

private theorem rotor_disk_end {V : Type*} [Fintype V] {d : ℕ}
    {p : RotorPoly V d} {N : V → ℕ} {c : ℝ}
    (hc : c ≠ 0) (htop : homogeneousComponent p.totalDegree p = c • rotorTop N)
    (hp : p.RealAxisRoots) (x y : V × Fin (d + 1) → ℝ)
    (hy : ∀ i : V, 0 < y (i, 0) ∧ ∑ a : Fin d, y (i, a.succ) ^ 2 < y (i, 0) ^ 2) :
    diskPoly p x y (rotorAxis V d) 1 0 ≠ 0 := by
  let F := diskPoly p x y (rotorAxis V d)
  have hF : Continuous (Function.uncurry F) := diskPoly_continuous _ _ _ _
  have hdF : ∀ t, Differentiable ℂ (F t) := diskPoly_differentiable _ _ _ _
  have : PreconnectedSpace (Iio (1 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Iio
  have hcont : Continuous (Function.uncurry fun t : Iio (1 : ℝ) => F t) :=
    hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hall := disk_deformation hcont (fun t => hdF t)
    (fun t => rotor_disk_boundary hc htop hp x y hy t.property)
    (t₀ := ⟨0, zero_lt_one⟩) (rotor_disk_initial hc htop x y hy)
  have : (𝓝[Iio (1 : ℝ)] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Iio]
    exact le_rfl)
  have he : ∀ᶠ t in 𝓝[Iio (1 : ℝ)] 1, ∀ w ∈ ball (0 : ℂ) 1, F t w ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun t ht w hw => hall ⟨t, ht⟩ w (ball_subset_closedBall hw)
  exact disk_limit_ne hF hdF (tendsto_id.mono_left nhdsWithin_le_nhds)
    ⟨1, rotor_disk_at_one hc htop x y hy 1⟩ he 0 (by simp)

theorem RotorAxisStable.proof : RotorAxisStable.Stmt := by
  intro d V _ p N ⟨_, c, hc, htop⟩ hp z hz
  let x (j : V × Fin (d + 1)) := (z j).re
  let y (j : V × Fin (d + 1)) := (z j).im
  have hy : ∀ i : V, 0 < y (i, 0) ∧ ∑ a : Fin d, y (i, a.succ) ^ 2 < y (i, 0) ^ 2 := hz
  have h := rotor_disk_end hc htop hp x y hy
  rw [diskPoly_line _ _ _ _ one_ne_zero zero_ne_one] at h
  have heq : (fun j => (x j : ℂ) + (y j : ℂ) * Complex.I) = z :=
    funext fun j => Complex.re_add_im (z j)
  simpa only [Complex.ofReal_one, sub_zero, add_zero, mul_one, div_one, one_mul, sub_self,
    mul_zero, zero_mul, one_pow, mul_comm Complex.I, heq] using h

end SigmaModel
