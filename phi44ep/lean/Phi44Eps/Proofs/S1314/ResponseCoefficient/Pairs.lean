module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.S8.Response.Closed
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.S7.Coupling.Convolution
import Phi44Eps.Proofs.S7.Flow.Signs

/-!
# The sums of the products in the flow equation, with a wave

Paper `paper/phi44eps.tex`, lines 5079–5090, with cosines. The weight is `cos(p·(x_j - x_k))`. For `n = 1, 2` every product in the flow equation displaces one point `x_i` by a sum of two
independent sites with even weights, the two-point function and the kernel `q`. If `i ∈ {j,k}`, the sum has the factors `Ĝ(p)` and `q̂(p)`; if not, it has the factors `X` and `∑ q`.
So the sums are `2 q̂ Ĝ²` for `n = 1` and `4 (q̂ Ĝ + X ∑ q) V̂₂` for `n = 2`.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse FlowRunning FlowEquations

/-- The weight `cos(p·(x_j - x_k))`. -/
@[expose] noncomputable def wave {m : ℕ} (j k : Fin m) (p : Space) (x : Fin m → Site) : ℝ := Real.cos (momentumDot p (x j - x k))

theorem abs_wave_le {m : ℕ} (j k : Fin m) (p : Space) (x : Fin m → Site) : |wave j k p x| ≤ 1 := Real.abs_cos_le_one _

/-! ### One displaced point -/

section Terms

variable {μ : Measure Field}

/-- The two-point function (copied from `Proofs/S8/Response/Pairs.lean`, like the next five lemmas). -/
private noncomputable def G (μ : Measure Field) (z : Site) : ℝ := signedCumulant μ (![0, z] : Fin 2 → Site)

private theorem two_points (hμ : IsGood μ) {κ : Type} [Fintype κ] [DecidableEq κ] (e : Fin 2 ≃ κ) (x : κ → Site) :
    signedCumulant μ x = G μ (x (e 0) - x (e 1)) := by
  have h1 : signedCumulant μ (x ∘ e) = signedCumulant μ (![x (e 1), x (e 0)] : Fin 2 → Site) := by
    rw [hμ.pair, hμ.pair, pairMoment_comm]
    rfl
  rw [G, ← FlowEquations.signedCumulant_comp_equiv μ e x, h1, ← hμ.invariant (Fin 2) (![0, x (e 0) - x (e 1)] : Fin 2 → Site) (x (e 1))]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem G_neg (hμ : IsGood μ) (z : Site) : G μ (-z) = G μ z := by
  rw [show G μ z = _ from two_points hμ (Equiv.refl _) (![0, z] : Fin 2 → Site)]
  simp

private theorem single_term (hμ : IsGood μ) {m : ℕ} (x : Fin m → Site) (i : Fin m) {C : Finset (Fin m)} (h : C = {i}) (a : Site) :
    signedCumulant μ (attachSite (fun j : C => x j) a) = G μ (x i - a) := by
  subst h
  let f : Fin 2 → Option ({i} : Finset (Fin m)) := ![some ⟨i, mem_singleton_self i⟩, none]
  have hf : Function.Bijective f := by
    constructor
    · intro j k hjk
      fin_cases j <;> fin_cases k <;> simp_all [f]
    · rintro (_ | ⟨j, hj⟩)
      · exact ⟨1, rfl⟩
      · obtain rfl := mem_singleton.1 hj
        exact ⟨0, rfl⟩
  exact two_points hμ (Equiv.ofBijective f hf) _

private theorem rest_term {m : ℕ} (x : Fin m → Site) (i : Fin m) {C : Finset (Fin m)} (h : C = {i}ᶜ) (b : Site) :
    signedCumulant μ (attachSite (fun j : C => x j) b) = signedCumulant μ (Function.update x i b) := by
  subst h
  let f : Option (({i} : Finset (Fin m))ᶜ : Finset (Fin m)) → Fin m := fun o => o.elim i fun j => j.1
  have hne (j : (({i} : Finset (Fin m))ᶜ : Finset (Fin m))) : j.1 ≠ i := fun h => mem_compl.1 j.2 (mem_singleton.2 h)
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | j) (_ | k) hjk
      · rfl
      · exact absurd hjk.symm (hne k)
      · exact absurd hjk (hne j)
      · exact congrArg some (Subtype.ext hjk)
    · intro j
      by_cases hj : j = i
      · exact ⟨none, hj.symm⟩
      · exact ⟨some ⟨j, by simpa using hj⟩, rfl⟩
  rw [← FlowEquations.signedCumulant_comp_equiv μ (Equiv.ofBijective f hf)]
  congr 1
  funext o
  rcases o with _ | j
  · simp [f, attachSite]
  · simp [f, attachSite, Function.update_of_ne (hne j)]

private theorem odd_one : ({B : Finset (Fin (2 * 1)) | Odd #B} : Finset (Finset (Fin (2 * 1)))) = univ.image fun i => {i} := by decide

private theorem odd_two : ({B : Finset (Fin (2 * 2)) | Odd #B} : Finset (Finset (Fin (2 * 2)))) = (univ.image fun i => {i}) ∪ univ.image fun i => {i}ᶜ := by decide

private theorem pairs_one (hμ : IsGood μ) (x : Fin (2 * 1) → Site) (a b : Site) :
    insertionPairs μ x a b = ∑ i, G μ (x i - a) * signedCumulant μ (Function.update x i b) := by
  rw [insertionPairs, odd_one, sum_image fun i _ j _ h => singleton_injective h]
  exact sum_congr rfl fun i _ => by rw [single_term hμ x i rfl, rest_term x i rfl]

private theorem pairs_two (hμ : IsGood μ) (x : Fin (2 * 2) → Site) (a b : Site) : insertionPairs μ x a b =
    ∑ i, (G μ (x i - a) * signedCumulant μ (Function.update x i b) + G μ (x i - b) * signedCumulant μ (Function.update x i a)) := by
  rw [insertionPairs, odd_two, sum_union (by decide), sum_image fun i _ j _ h => singleton_injective h,
    sum_image fun i _ j _ h => singleton_injective (compl_injective h), sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [single_term hμ x i rfl, rest_term x i rfl]
  · rw [rest_term x i rfl, single_term hμ x i (compl_compl _), mul_comm]

end Terms

/-- The family translated so that its first point is `0`. -/
private def pin {m : ℕ} (hm : 0 < m) (z : Fin m → Site) : PinnedFamily Site m := ⟨fun l => z l - z ⟨0, hm⟩, fun l hl => by
  rw [show l = ⟨0, hm⟩ from Fin.ext hl]
  exact sub_self _⟩

/-- The families with one displaced point: `(x,a,b) ↦ (x with b in place of x_i, x_i - a, a - b)`. -/
private def displace {m : ℕ} (hm : 0 < m) (i : Fin m) : PinnedFamily Site m × Site × Site ≃ PinnedFamily Site m × Site × Site where
  toFun t := (pin hm (Function.update t.1.1 i t.2.2), t.1.1 i - t.2.1, t.2.1 - t.2.2)
  invFun t := (pin hm (Function.update t.1.1 i (t.1.1 i + t.2.1 + t.2.2)),
    t.1.1 i + t.2.2 - Function.update t.1.1 i (t.1.1 i + t.2.1 + t.2.2) ⟨0, hm⟩, t.1.1 i - Function.update t.1.1 i (t.1.1 i + t.2.1 + t.2.2) ⟨0, hm⟩)
  left_inv := fun ⟨⟨x, hx⟩, a, b⟩ => by
    have h0 : x ⟨0, hm⟩ = 0 := hx _ rfl
    set c := Function.update x i b ⟨0, hm⟩ with hc
    have h1 : Function.update (fun l => Function.update x i b l - c) i (Function.update x i b i - c + (x i - a) + (a - b)) = fun l => x l - c := by
      funext l
      rcases eq_or_ne l i with rfl | hl
      · rw [Function.update_self, Function.update_self]
        abel
      · rw [Function.update_of_ne hl, Function.update_of_ne hl]
    refine Prod.ext (Subtype.ext (funext fun l => ?_)) (Prod.ext ?_ ?_)
    · change Function.update (fun l => Function.update x i b l - c) i (Function.update x i b i - c + (x i - a) + (a - b)) l -
        Function.update (fun l => Function.update x i b l - c) i (Function.update x i b i - c + (x i - a) + (a - b)) ⟨0, hm⟩ = x l
      rw [h1]
      simp [h0]
    · change Function.update x i b i - c + (a - b) - Function.update (fun l => Function.update x i b l - c) i (Function.update x i b i - c + (x i - a) + (a - b)) ⟨0, hm⟩ = a
      rw [h1, Function.update_self]
      change b - c + (a - b) - (x ⟨0, hm⟩ - c) = a
      rw [h0]
      abel
    · change Function.update x i b i - c - Function.update (fun l => Function.update x i b l - c) i (Function.update x i b i - c + (x i - a) + (a - b)) ⟨0, hm⟩ = b
      rw [h1, Function.update_self]
      change b - c - (x ⟨0, hm⟩ - c) = b
      rw [h0]
      abel
  right_inv := fun ⟨⟨y, hy⟩, u, v⟩ => by
    have h0 : y ⟨0, hm⟩ = 0 := hy _ rfl
    set c := Function.update y i (y i + u + v) ⟨0, hm⟩ with hc
    have h1 : Function.update (fun l => Function.update y i (y i + u + v) l - c) i (y i - c) = fun l => y l - c := by
      funext l
      rcases eq_or_ne l i with rfl | hl
      · rw [Function.update_self]
      · rw [Function.update_of_ne hl, Function.update_of_ne hl]
    refine Prod.ext (Subtype.ext (funext fun l => ?_)) (Prod.ext ?_ ?_)
    · change Function.update (fun l => Function.update y i (y i + u + v) l - c) i (y i - c) l -
        Function.update (fun l => Function.update y i (y i + u + v) l - c) i (y i - c) ⟨0, hm⟩ = y l
      rw [h1]
      simp [h0]
    · change Function.update y i (y i + u + v) i - c - (y i + v - c) = u
      rw [Function.update_self]
      abel
    · change y i + v - c - (y i - c) = v
      abel

/-! ### Sums over two independent sites with even weights -/

/-- An odd summable function has the sum `0`. -/
private theorem hasSum_odd {f : Site → ℝ} (hf : Summable f) (h : ∀ z, f (-z) = -f z) : HasSum f 0 := by
  have h1 := (Equiv.neg Site).tsum_eq f
  simp only [Equiv.neg_apply, h, tsum_neg] at h1
  rw [show (0 : ℝ) = ∑' z, f z by linarith]
  exact hf.hasSum

private theorem momentumDot_add (p : Space) (x y : Site) : momentumDot p (x + y) = momentumDot p x + momentumDot p y := by
  rw [← sub_neg_eq_add, Fourier.momentumDot_sub_right, Fourier.momentumDot_neg_right, sub_neg_eq_add]

variable {T : Type} {v θ : T → ℝ} {f q : Site → ℝ} {p : Space} {a F K : ℝ}

/-- The angle `θ + p·(u+w)` gives the factor `f̂ q̂`. -/
theorem hasSum_angle (hv : Summable v) (ha : HasSum (fun t => v t * Real.cos (θ t)) a) (hf : Summable f) (hf' : ∀ z, f (-z) = f z)
    (hF : HasSum (fun z => f z * Real.cos (momentumDot p z)) F) (hq : Summable q) (hq' : ∀ z, q (-z) = q z)
    (hK : HasSum (fun z => q z * Real.cos (momentumDot p z)) K) :
    HasSum (fun t : T × Site × Site => v t.1 * (f t.2.1 * q t.2.2) * Real.cos (θ t.1 + momentumDot p (t.2.1 + t.2.2))) (a * (F * K)) := by
  have hs : Summable fun t => v t * Real.sin (θ t) := hv.abs.of_norm_bounded fun t => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  have ho {r : Site → ℝ} (hr : Summable r) (hr' : ∀ z, r (-z) = r z) : HasSum (fun z => r z * Real.sin (momentumDot p z)) 0 := by
    refine hasSum_odd (hr.abs.of_norm_bounded fun t => ?_) fun z => ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
    · rw [hr', Fourier.momentumDot_neg_right, Real.sin_neg, mul_neg]
  have h1 := Coupling.hasSum_mul_pair ha (Coupling.hasSum_mul_pair hF hK)
  have h2 := Coupling.hasSum_mul_pair ha (Coupling.hasSum_mul_pair (ho hf hf') (ho hq hq'))
  have h3 := Coupling.hasSum_mul_pair hs.hasSum (Coupling.hasSum_mul_pair (ho hf hf') hK)
  have h4 := Coupling.hasSum_mul_pair hs.hasSum (Coupling.hasSum_mul_pair hF (ho hq hq'))
  have h5 := ((h1.sub h2).sub h3).sub h4
  simp only [mul_zero, zero_mul, sub_zero] at h5
  refine h5.congr_fun fun t => ?_
  rw [momentumDot_add, Real.cos_add, Real.cos_add, Real.sin_add]
  ring

/-- The case of two sites. -/
theorem hasSum_two_sites (hf : Summable f) (hf' : ∀ z, f (-z) = f z) (hF : HasSum (fun z => f z * Real.cos (momentumDot p z)) F) :
    HasSum (fun t : Site × Site => f t.1 * f t.2 * Real.cos (momentumDot p (t.1 + t.2))) (F ^ 2) := by
  have h1 : HasSum (fun _ : Unit => (1 : ℝ) * Real.cos 0) 1 := by simp
  have h := (Equiv.punitProd (Site × Site)).symm.hasSum_iff.2 (hasSum_angle (hasSum_unique fun _ : Unit => (1 : ℝ)).summable h1 hf hf' hF hf hf' hF)
  rw [one_mul, ← pow_two] at h
  refine h.congr_fun fun t => ?_
  change _ = 1 * (f t.1 * f t.2) * Real.cos (0 + momentumDot p (t.1 + t.2))
  rw [one_mul, zero_add]

/-- The case of three sites. -/
theorem hasSum_three_sites (hf : Summable f) (hf' : ∀ z, f (-z) = f z) (hF : HasSum (fun z => f z * Real.cos (momentumDot p z)) F) :
    HasSum (fun t : Site × Site × Site => f t.1 * (f t.2.1 * f t.2.2) * Real.cos (momentumDot p (t.1 + (t.2.1 + t.2.2)))) (F ^ 3) := by
  have h := hasSum_angle hf hF hf hf' hF hf hf' hF
  rw [show F * (F * F) = F ^ 3 by ring] at h
  refine h.congr_fun fun t => ?_
  rw [momentumDot_add p t.1]

/-! ### The sums -/

variable {μ : Measure Field}

private theorem hasSum_G (hc : Converge μ) : Summable (G μ) ∧ HasSum (G μ) (rSum μ 1 (wOne 1)) ∧
    ∀ p, HasSum (fun z => G μ z * Real.cos (momentumDot p z)) (rSum μ 1 (wave (0 : Fin 2) (1 : Fin 2) p)) := by
  have h1 : HasSum (G μ) (rSum μ 1 (wOne 1)) := by
    refine (pinnedEquiv.hasSum_iff.2 hc.one.hasSum).congr_fun fun z => ?_
    exact (one_mul _).symm
  refine ⟨h1.summable, h1, fun p => ?_⟩
  have h2 : Summable fun x : PinnedFamily Site (2 * 1) => wave (0 : Fin 2) (1 : Fin 2) p x.1 * signedCumulant μ x.1 := hc.one.abs.of_norm_bounded fun x => by
    rw [wOne, one_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le _ _ _ _)
  refine (pinnedEquiv.hasSum_iff.2 h2.hasSum).congr_fun fun z => ?_
  change _ = Real.cos (momentumDot p (0 - z)) * G μ z
  rw [zero_sub, Fourier.momentumDot_neg_right, Real.cos_neg, mul_comm]

/-- The two-point function: its sum, its symmetry and its transform. -/
theorem hasSum_twoPoint (hc : Converge μ) (hμ : IsGood μ) : HasSum (twoPoint μ) (rSum μ 1 (wOne 1)) ∧ (∀ z, twoPoint μ (-z) = twoPoint μ z) ∧
    ∀ p, HasSum (fun z => twoPoint μ z * Real.cos (momentumDot p z)) (rSum μ 1 (wave (0 : Fin 2) (1 : Fin 2) p)) := by
  have e : G μ = twoPoint μ := funext fun z => hμ.pair _
  obtain ⟨-, h1, h2⟩ := hasSum_G hc
  rw [← e]
  exact ⟨h1, G_neg hμ, h2⟩

/-- The sum with the displaced point `i`. -/
private theorem hasSum_displaced (hc : Converge μ) (hμ : IsGood μ) (hq : Summable q) (hq' : ∀ z, q (-z) = q z) (hK : HasSum (fun z => q z * Real.cos (momentumDot p z)) K)
    {m : ℕ} (hm : 0 < m) (hV : Summable fun x : PinnedFamily Site m => signedCumulant μ x.1) {j k : Fin m} (hjk : j ≠ k) (i : Fin m) :
    HasSum (fun t : PinnedFamily Site m × Site × Site => wave j k p t.1.1 * (q (t.2.1 - t.2.2) * (G μ (t.1.1 i - t.2.1) * signedCumulant μ (Function.update t.1.1 i t.2.2))))
      ((∑' x : PinnedFamily Site m, wave j k p x.1 * signedCumulant μ x.1) *
        if i = j ∨ i = k then rSum μ 1 (wave (0 : Fin 2) (1 : Fin 2) p) * K else rSum μ 1 (wOne 1) * ∑' z, q z) := by
  obtain ⟨g1, g2, g3⟩ := hasSum_G hc
  have hw : Summable fun x : PinnedFamily Site m => wave j k p x.1 * signedCumulant μ x.1 := hV.abs.of_norm_bounded fun x => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le _ _ _ _)
  -- the summand in the new coordinates
  have key (t : PinnedFamily Site m × Site × Site) : wave j k p t.1.1 * (q (t.2.1 - t.2.2) * (G μ (t.1.1 i - t.2.1) * signedCumulant μ (Function.update t.1.1 i t.2.2))) =
      signedCumulant μ (displace hm i t).1.1 * (G μ (displace hm i t).2.1 * q (displace hm i t).2.2) * wave j k p t.1.1 := by
    have h : signedCumulant μ (displace hm i t).1.1 = signedCumulant μ (Function.update t.1.1 i t.2.2) := by
      change signedCumulant μ (fun l => Function.update t.1.1 i t.2.2 l - Function.update t.1.1 i t.2.2 ⟨0, hm⟩) = _
      simpa only [sub_eq_add_neg] using hμ.invariant (Fin m) (Function.update t.1.1 i t.2.2) (-Function.update t.1.1 i t.2.2 ⟨0, hm⟩)
    rw [h]
    change _ = _ * (G μ (t.1.1 i - t.2.1) * q (t.2.1 - t.2.2)) * _
    ring
  have hdiff (t : PinnedFamily Site m × Site × Site) (l : Fin m) : t.1.1 l = (displace hm i t).1.1 l + (if l = i then (displace hm i t).2.1 + (displace hm i t).2.2 else 0) +
      Function.update t.1.1 i t.2.2 ⟨0, hm⟩ := by
    change _ = Function.update t.1.1 i t.2.2 l - Function.update t.1.1 i t.2.2 ⟨0, hm⟩ + (if l = i then t.1.1 i - t.2.1 + (t.2.1 - t.2.2) else 0) + _
    split_ifs with h
    · subst h
      rw [Function.update_self]
      abel
    · rw [Function.update_of_ne h]
      abel
  simp only [key]
  have hv (y : PinnedFamily Site m) : wave j k p y.1 * signedCumulant μ y.1 = signedCumulant μ y.1 * Real.cos (momentumDot p (y.1 j - y.1 k)) := mul_comm _ _
  have hv' (y : PinnedFamily Site m) : wave j k p y.1 * signedCumulant μ y.1 = signedCumulant μ y.1 * Real.cos (-momentumDot p (y.1 j - y.1 k)) := by
    rw [Real.cos_neg, hv]
  by_cases hj : i = j
  · rw [ite_eq_left (Or.inl hj)]
    refine ((displace hm i).hasSum_iff.2 (hasSum_angle hV (hw.hasSum.congr_fun fun y => (hv y).symm) g1 (G_neg hμ) (g3 p) hq hq' hK)).congr_fun fun t => ?_
    rw [Function.comp_apply, wave, hdiff t j, hdiff t k, ite_eq_left hj.symm, ite_eq_right (show k ≠ i from fun h => hjk (hj.symm.trans h.symm))]
    rw [← momentumDot_add]
    congr 3
    abel
  by_cases hk : i = k
  · rw [ite_eq_left (Or.inr hk)]
    refine ((displace hm i).hasSum_iff.2 (hasSum_angle hV (hw.hasSum.congr_fun fun y => (hv' y).symm) g1 (G_neg hμ) (g3 p) hq hq' hK)).congr_fun fun t => ?_
    rw [Function.comp_apply, wave, hdiff t j, hdiff t k, ite_eq_left hk.symm, ite_eq_right (Ne.symm hj), ← Real.cos_neg (momentumDot p _)]
    rw [← Fourier.momentumDot_neg_right, ← Fourier.momentumDot_neg_right, ← momentumDot_add]
    congr 3
    abel
  · rw [ite_eq_right (not_or.2 ⟨hj, hk⟩)]
    refine ((displace hm i).hasSum_iff.2 (Coupling.hasSum_mul_pair hw.hasSum (Coupling.hasSum_mul_pair g2 hq.hasSum))).congr_fun fun t => ?_
    rw [Function.comp_apply, wave, wave, hdiff t j, hdiff t k, ite_eq_right (Ne.symm hj), ite_eq_right (Ne.symm hk), add_zero, add_zero, add_sub_add_right_eq_sub]
    ring

/-- `n = 1` with a wave. -/
theorem rPairs_one_wave (hc : Converge μ) (hμ : IsGood μ) (hq : Summable q) (hq' : ∀ z, q (-z) = q z) (hK : HasSum (fun z => q z * Real.cos (momentumDot p z)) K) :
    rPairs μ 1 q (wave (0 : Fin 2) (1 : Fin 2) p) = 2 * (K * rSum μ 1 (wave (0 : Fin 2) (1 : Fin 2) p) ^ 2) := by
  have hV : Summable fun x : PinnedFamily Site (2 * 1) => signedCumulant μ x.1 := by simpa only [wOne, one_mul] using hc.one
  have h (i : Fin (2 * 1)) := hasSum_displaced hc hμ hq hq' hK (by norm_num : 0 < 2 * 1) hV (show (0 : Fin (2 * 1)) ≠ (1 : Fin 2) by decide) i
  have h1 := hasSum_sum (s := univ) fun i _ => h i
  have h2 : ∀ i : Fin (2 * 1), i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by decide
  simp only [h2, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine (HasSum.tsum_eq (h1.congr_fun fun t => ?_)).trans ?_
  · rw [pairs_one hμ, mul_sum, mul_sum]
  · change _ * (rSum μ 1 (wave (0 : Fin 2) (1 : Fin 2) p) * _) = _
    push_cast
    ring

/-- `n = 2` with a wave between the last two points. -/
theorem rPairs_two_wave (hc : Converge μ) (hμ : IsGood μ) (hq : Summable q) (hq' : ∀ z, q (-z) = q z) (hK : HasSum (fun z => q z * Real.cos (momentumDot p z)) K) :
    rPairs μ 2 q (wave (2 : Fin 4) (3 : Fin 4) p) =
      4 * ((K * rSum μ 1 (wave (0 : Fin 2) (1 : Fin 2) p) + (∑' z, q z) * rSum μ 1 (wOne 1)) * rSum μ 2 (wave (2 : Fin 4) (3 : Fin 4) p)) := by
  have hV : Summable fun x : PinnedFamily Site (2 * 2) => signedCumulant μ x.1 := by simpa only [wOne, one_mul] using hc.two
  have h (i : Fin (2 * 2)) := hasSum_displaced hc hμ hq hq' hK (by norm_num : 0 < 2 * 2) hV (show (2 : Fin 4) ≠ (3 : Fin 4) by decide) i
  have h' (i : Fin (2 * 2)) := ((Equiv.refl (PinnedFamily Site (2 * 2))).prodCongr (Equiv.prodComm Site Site)).hasSum_iff.2 (h i)
  have h1 := hasSum_sum (s := univ) fun i _ => (h i).add (h' i)
  refine (HasSum.tsum_eq (h1.congr_fun fun t => ?_)).trans ?_
  · rw [pairs_two hμ, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change _ = _ + wave (2 : Fin 4) (3 : Fin 4) p t.1.1 * (q (t.2.2 - t.2.1) * (G μ (t.1.1 i - t.2.2) * signedCumulant μ (Function.update t.1.1 i t.2.1)))
    rw [← hq' (t.2.2 - t.2.1), neg_sub]
    ring
  · change ∑ i : Fin 4, (rSum μ 2 (wave (2 : Fin 4) (3 : Fin 4) p) * _ + rSum μ 2 (wave (2 : Fin 4) (3 : Fin 4) p) * _) = _
    rw [Fin.sum_univ_four]
    simp only [show ¬((0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3) by decide, show ¬((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3) by decide, true_or, or_true, ite_true, ite_false]
    ring

end Phi44Eps.Proofs.ResponseWave
