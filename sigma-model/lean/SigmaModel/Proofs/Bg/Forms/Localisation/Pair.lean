module

public import SigmaModel.Statements.Bg.Forms.Mixed
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Bg.Forms.Localisation.Blocks
import SigmaModel.Proofs.Bg.Forms.Localisation.Proof
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# LocalisationPair

The bond error for a Gibbs potential and an additional weight supported on `P`.
The mixed Hessian and ambient-coordinate contraction use L5456–L5469, L5729–L5747,
and L5785–L5791.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.Localisation

open FormCalc

section Hessian

variable {ι : Type} [Fintype ι] {n : ℕ}

local notation "E" => (ι → Amb n)

private theorem pairPotential_smooth (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (pairPotential β c g) := by
  unfold pairPotential
  apply ContDiff.neg
  apply ContDiff.mul contDiff_const
  apply ContDiff.add
  · apply ContDiff.div_const
    exact ContDiff.sum fun x _ => ContDiff.sum fun y _ =>
      contDiff_const.mul ((contDiff_apply ℝ (Amb n) x).inner ℝ (contDiff_apply ℝ (Amb n) y))
  · exact ContDiff.sum fun x _ => contDiff_const.inner ℝ (contDiff_apply ℝ (Amb n) x)

private theorem pairPotential_deriv (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (u a : E) :
    fderiv ℝ (pairPotential β c g) u a =
      -(β * ((∑ x, ∑ y, c x y * ⟪a x, u y⟫_ℝ) + ∑ x, ⟪g x, a x⟫_ℝ)) := by
  let L (x : ι) : E →L[ℝ] Amb n := ContinuousLinearMap.proj x
  have hb (x y : ι) :=
    (((L x).hasFDerivAt (x := u)).inner ℝ ((L y).hasFDerivAt (x := u))).const_mul (c x y)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun y _ => hb x y
  have hg := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    ((hasFDerivAt_const (g x) u).inner ℝ ((L x).hasFDerivAt (x := u)))
  have hd := ((((hsum.const_mul (2⁻¹ : ℝ)).add hg).const_mul β).neg).fderiv
  have he : pairPotential β c g =
      fun z => -(β * ((2⁻¹ : ℝ) * (∑ x, ∑ y, c x y * ⟪z x, z y⟫_ℝ) +
        ∑ x, ⟪g x, z x⟫_ℝ)) := by
    funext z
    rw [pairPotential, div_eq_inv_mul]
  change fderiv ℝ (fun z : E => -(β * ((2⁻¹ : ℝ) *
    (∑ x, ∑ y, c x y * ⟪z x, z y⟫_ℝ) + ∑ x, ⟪g x, z x⟫_ℝ))) u = _ at hd
  rw [he, hd]
  simp only [neg_apply, smul_apply, add_apply, sum_apply, smul_eq_mul,
    fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearMap.prod_apply, inner_zero_left, add_zero]
  change -(β * ((2⁻¹ : ℝ) * (∑ x, ∑ y, c x y * (⟪u x, a y⟫_ℝ + ⟪a x, u y⟫_ℝ))
    + ∑ x, ⟪g x, a x⟫_ℝ)) = _
  simp only [mul_add, Finset.sum_add_distrib]
  have hswap : (∑ x, ∑ y, c x y * ⟪u x, a y⟫_ℝ) = ∑ x, ∑ y, c x y * ⟪a x, u y⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [hc y x, real_inner_comm (u y) (a x)]
  rw [hswap]
  ring

private theorem pairPotential_hessian (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (u a b : E) :
    fderiv ℝ (fderiv ℝ (pairPotential β c g)) u a b =
      -(β * ∑ x, ∑ y, c x y * ⟪b x, a y⟫_ℝ) := by
  let L (y : ι) : E →L[ℝ] Amb n := ContinuousLinearMap.proj y
  have hU := pairPotential_smooth β c g
  have hD := (hU.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).differentiable (by simp) u
  have hl := hD.hasFDerivAt.clm_apply (hasFDerivAt_const b u)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun y _ =>
      (((innerSL ℝ (b x)).comp (L y)).hasFDerivAt (x := u)).const_mul (c x y)
  have hr := ((hsum.add (hasFDerivAt_const (∑ x, ⟪g x, b x⟫_ℝ) u)).const_mul β).neg
  have he : (fun t => fderiv ℝ (pairPotential β c g) t b) =
      fun t => -(β * ((∑ x, ∑ y, c x y * ⟪b x, t y⟫_ℝ) + ∑ x, ⟪g x, b x⟫_ℝ)) :=
    funext fun t => pairPotential_deriv β c g hc t b
  rw [he] at hl
  have hh := congrArg (fun M : E →L[ℝ] ℝ => M a) (hl.unique hr)
  simpa [L, ContinuousLinearMap.flip_apply, innerSL_apply_apply] using hh

private theorem weight_hessian_off (K : E → ℝ) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (P : Set ι)
    (hlocal : ∀ u v, Set.EqOn u v P → K u = K v) (u a b : E)
    (ha : ∀ x ∈ P, a x = 0) :
    fderiv ℝ (fderiv ℝ K) u a b = 0 := by
  have hz (v : E) : fderiv ℝ K v a = 0 := by
    have hp : HasDerivAt (fun t : ℝ => v + t • a) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const a |>.const_add v
    have hF : HasFDerivAt K (fderiv ℝ K v) ((fun t : ℝ => v + t • a) 0) := by
      simpa using (hK.differentiable (by simp) v).hasFDerivAt
    have h := hF.comp_hasDerivAt 0 hp
    have he : K ∘ (fun t : ℝ => v + t • a) = fun _ => K v := by
      funext t
      exact hlocal _ _ fun x hx => by simp [ha x hx]
    rw [he] at h
    exact h.unique (hasDerivAt_const _ _)
  have hD := (hK.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).differentiable (by simp) u
  have hl := hD.hasFDerivAt.clm_apply (hasFDerivAt_const a u)
  have he : (fun v => fderiv ℝ K v a) = fun _ => 0 := funext hz
  rw [he] at hl
  have h := congrArg (fun M : E →L[ℝ] ℝ => M b) (hl.unique (hasFDerivAt_const 0 u))
  have hs := (hK.contDiffAt (x := u)).isSymmSndFDerivAt (by simp)
  rw [hs.eq]
  simpa [ContinuousLinearMap.flip_apply] using h

end Hessian

section Contraction

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private theorem contract_tang (e v : Amb n) (a : Fin n → 𝕜)
    (ha : ∑ i, ((e i : ℝ) : 𝕜) * a i = 0) :
    (∑ i, (⟪tang e (basisVec i), v⟫_ℝ : 𝕜) * a i) = ∑ i, ((v i : ℝ) : 𝕜) * a i := by
  have h (i : Fin n) :
      ⟪tang e (basisVec i), v⟫_ℝ = v i - e i * ⟪e, v⟫_ℝ := by
    rw [tang, inner_sub_left, real_inner_smul_left,
      real_inner_comm v (basisVec i), FormClasses.inner_basisVec, FormClasses.inner_basisVec]
  simp_rw [h, RCLike.ofReal_sub, RCLike.ofReal_mul, sub_mul, Finset.sum_sub_distrib]
  simp_rw [mul_right_comm _ (⟪e, v⟫_ℝ : 𝕜) (a _)]
  rw [← Finset.sum_mul, ha, zero_mul, sub_zero]

private theorem contract_coordinate (e : Amb n) (a : Fin n → 𝕜)
    (ha : ∑ i, ((e i : ℝ) : 𝕜) * a i = 0) (j : Fin n) :
    (∑ i, ((tang e (basisVec i) j : ℝ) : 𝕜) * a i) = a j := by
  classical
  have h := contract_tang e (basisVec j) a ha
  simp only [FormClasses.inner_basisVec] at h
  simpa [basisVec, PiLp.single_apply, eq_comm] using h

private theorem contract_pair (e f : Amb n) (a b : Fin n → 𝕜)
    (ha : ∑ i, ((e i : ℝ) : 𝕜) * a i = 0)
    (hb : ∑ i, ((f i : ℝ) : 𝕜) * b i = 0) :
    (∑ i, ∑ j, (⟪tang e (basisVec i), tang f (basisVec j)⟫_ℝ : 𝕜) *
      (starRingEnd 𝕜 (a i) * b j)) = ∑ i, starRingEnd 𝕜 (a i) * b i := by
  have ha' : ∑ i, ((e i : ℝ) : 𝕜) * starRingEnd 𝕜 (a i) = 0 := by
    simpa only [map_sum, map_mul, map_zero, RCLike.conj_ofReal] using
      congrArg (starRingEnd 𝕜) ha
  calc
    _ = ∑ i, starRingEnd 𝕜 (a i) * ∑ j,
        (⟪tang f (basisVec j), tang e (basisVec i)⟫_ℝ : 𝕜) * b j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [real_inner_comm (tang e (basisVec i))]
        ring
    _ = ∑ i, starRingEnd 𝕜 (a i) * ∑ j, ((tang e (basisVec i) j : ℝ) : 𝕜) * b j := by
      simp_rw [contract_tang f _ b hb]
    _ = ∑ j, (∑ i, ((tang e (basisVec i) j : ℝ) : 𝕜) * starRingEnd 𝕜 (a i)) * b j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp_rw [contract_coordinate e _ ha']

private theorem real_contract_pair (e f : Amb n) (a b : Fin n → 𝕜)
    (ha : ∑ i, ((e i : ℝ) : 𝕜) * a i = 0)
    (hb : ∑ i, ((f i : ℝ) : 𝕜) * b i = 0) :
    (∑ i, ∑ j, ⟪tang e (basisVec i), tang f (basisVec j)⟫_ℝ *
      RCLike.re (starRingEnd 𝕜 (a i) * b j)) =
      ∑ i, RCLike.re (starRingEnd 𝕜 (a i) * b i) := by
  simpa only [map_sum, RCLike.re_ofReal_mul] using
    congrArg (RCLike.re : 𝕜 →+ ℝ) (contract_pair e f a b ha hb)

variable {ι : Type} [Fintype ι] {p : ℕ}

private theorem first_slot_tangent (q : Config ι n) (A : Arr 𝕜 ι n (p + 1))
    (hA : A ∈ fibre 𝕜 q (p + 1)) (x : ι) (I : Idx ι n p) :
    ∑ i, (((q x : Amb n) i : ℝ) : 𝕜) * A (Fin.cons (x, i) I) = 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    exact Finset.sum_of_isEmpty _
  · let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let B : Idx ι n (p + 1) := Fin.cons (x, j) I
    have hi (i : Fin n) : Function.update B 0 (x, i) = Fin.cons (x, i) I := by
      funext k
      cases k using Fin.cases <;> simp [B, Function.update]
    simpa only [hi] using hA.2 B 0 x

end Contraction

section BondError


variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

local notation "E" => (ι → Amb n)

omit [Fintype ι] in
private theorem frame_off (q : Config ι n) (x z : ι) (i : Fin n) (hz : z ≠ x) :
    frame q (x, i) z = 0 := by
  classical
  simp [frame, ambFrame, Pi.single_eq_of_ne hz]

private theorem bond_hessian (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hc : ∀ x y, c x y = c y x) (q : Config ι n) (x y : ι) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ (pairPotential β c g)) (ambient q) (frame q (x, i))
      (frame q (y, j)) =
      (-β * c x y) * ⟪tang (q x) (basisVec i), tang (q y) (basisVec j)⟫_ℝ := by
  classical
  rw [pairPotential_hessian β c g hc]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp only [frame, ambFrame, Pi.single_eq_same, ambient]
      rw [hc y x, real_inner_comm (tang (q y) (basisVec j))]
      ring
    · intro z _ hz
      rw [frame_off q x z i hz, inner_zero_right, mul_zero]
    · simp
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro a _
    rw [frame_off q y z j hz, inner_zero_left, mul_zero]
  · simp

private theorem cutoff_weight_hess (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : E → ℝ) (P : Set ι) (hc : ∀ x y, c x y = c y x)
    (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (hlocal : ∀ u v, Set.EqOn u v P → K u = K v)
    (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ x ∈ P, ∀ y ∈ P, ∀ l : Fin p → ι, cutoffDiff Φ x y l = 0)
    (q : Config ι n) (x y : ι) (i j : Fin n) (l : Fin p → ι) :
    cutoffDiff Φ x y l ^ 2 *
        fderiv ℝ (fderiv ℝ (fun u => pairPotential β c g u + K u)) (ambient q)
          (frame q (x, i)) (frame q (y, j)) =
      (-β * c x y) * cutoffDiff Φ x y l ^ 2 *
        ⟪tang (q x) (basisVec i), tang (q y) (basisVec j)⟫_ℝ := by
  have hU := pairPotential_smooth β c g
  have hd : fderiv ℝ (fun u => pairPotential β c g u + K u) =
      fderiv ℝ (pairPotential β c g) + fderiv ℝ K :=
    funext fun u => fderiv_add (hU.differentiable (by simp) u) (hK.differentiable (by simp) u)
  rw [hd, fderiv_add ((hU.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).differentiable (by simp) _)
    ((hK.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).differentiable (by simp) _)]
  simp only [add_apply]
  rw [mul_add, bond_hessian β c g hc]
  have hz : cutoffDiff Φ x y l ^ 2 *
      fderiv ℝ (fderiv ℝ K) (ambient q) (frame q (x, i)) (frame q (y, j)) = 0 := by
    by_cases hx : x ∈ P
    · by_cases hy : y ∈ P
      · simp [hΦ x hx y hy l]
      · have hs := (hK.contDiffAt (x := ambient q)).isSymmSndFDerivAt (by simp)
        rw [hs.eq, weight_hessian_off K hK P hlocal _ _ _]
        · simp
        · exact fun z hz => frame_off q y z j (fun e => hy (e ▸ hz))
    · rw [weight_hessian_off K hK P hlocal _ _ _]
      · simp
      · exact fun z hz => frame_off q x z i (fun e => hx (e ▸ hz))
  rw [hz, add_zero]
  ring

private theorem collapse_bond_sum (q : Config ι n) (A : Arr 𝕜 ι n (p + 1))
    (hA : A ∈ fibre 𝕜 q (p + 1)) (x y : ι) (s : Idx ι n p → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p,
      s I * (⟪tang (q x) (basisVec i), tang (q y) (basisVec j)⟫_ℝ *
        RCLike.re (starRingEnd 𝕜 (A (Fin.cons (x, i) I)) * A (Fin.cons (y, j) I)))) =
      ∑ i : Fin n, ∑ I : Idx ι n p,
        s I * RCLike.re (starRingEnd 𝕜 (A (Fin.cons (x, i) I)) * A (Fin.cons (y, i) I)) := by
  let r (i j : Fin n) (I : Idx ι n p) :=
    RCLike.re (starRingEnd 𝕜 (A (Fin.cons (x, i) I)) * A (Fin.cons (y, j) I))
  let h (i j : Fin n) := ⟪tang (q x) (basisVec i), tang (q y) (basisVec j)⟫_ℝ
  change (∑ i, ∑ j, ∑ I, s I * (h i j * r i j I)) = ∑ i, ∑ I, s I * r i i I
  calc
    _ = ∑ i, ∑ I, ∑ j, s I * (h i j * r i j I) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ I, s I * ∑ i, ∑ j, h i j * r i j I := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ I, s I * ∑ i, r i i I := by
      refine Finset.sum_congr rfl fun I _ => ?_
      congr 1
      exact real_contract_pair (q x) (q y) (fun i => A (Fin.cons (x, i) I))
        (fun j => A (Fin.cons (y, j) I)) (first_slot_tangent q A hA x I)
        (first_slot_tangent q A hA y I)
    _ = _ := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]

private theorem pair_error_integral (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : E → ℝ) (P : Set ι) (hc : ∀ x y, c x y = c y x)
    (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (hlocal : ∀ u v, Set.EqOn u v P → K u = K v)
    (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ x ∈ P, ∀ y ∈ P, ∀ l : Fin p → ι, cutoffDiff Φ x y l = 0)
    (V : FormSp 𝕜 ν (p + 1)) (x y : ι) :
    (∫ q, ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p, cutoffDiff Φ x y (labels I) ^ 2 *
      fderiv ℝ (fderiv ℝ (fun u => pairPotential β c g u + K u)) (ambient q)
        (frame q (x, i)) (frame q (y, j)) *
      RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
        V.val q (Fin.cons (y, j) I)) ∂ν) =
      (-β * c x y) * ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, cutoffDiff Φ x y (labels I) ^ 2 *
        RCLike.re (starRingEnd 𝕜 (V.val q (Fin.cons (x, i) I)) *
          V.val q (Fin.cons (y, i) I)) ∂ν := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [V.property] with q hq
  simp_rw [cutoff_weight_hess β c g K P hc hK hlocal Φ hΦ, mul_assoc]
  simp only [← Finset.mul_sum]
  rw [collapse_bond_sum q (V.val q) hq x y (fun I => cutoffDiff Φ x y (labels I) ^ 2)]


private theorem pair_mixedCutoffError (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : E → ℝ) (P : Set ι) (hc : ∀ x y, c x y = c y x)
    (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (hlocal : ∀ u v, Set.EqOn u v P → K u = K v)
    (w : ι → ℝ) (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ x ∈ P, ∀ y ∈ P, ∀ l : Fin p → ι, cutoffDiff Φ x y l = 0)
    (V : FormSp 𝕜 ν (p + 1)) :
    mixedCutoffError (fun u => pairPotential β c g u + K u) w Φ V =
      -cutoffError β c w Φ V := by
  classical
  unfold mixedCutoffError cutoffError
  rw [← mul_neg]
  congr 1
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [pair_error_integral β c g K P hc hK hlocal Φ hΦ]
  by_cases hxy : x = y
  · subst y
    simp [cutoffDiff]
  · simp only [hxy, ite_false]
    ring

end BondError

private theorem localisationPair_proof : LocalisationPair.Stmt := by
  intro 𝕜 _ ι _ n p hn β c g K P hc hK hlocal w hw Φ hsym hΦ ν V V₁ V₂ f T hf hT h₁ h₂
  let U := fun u => pairPotential β c g u + K u
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := (pairPotential_smooth β c g).add hK
  obtain ⟨f₁, f₂, T₁, T₂, hf₁, hT₁, hf₂, hT₂, hE⟩ :=
    Localisation.proof 𝕜 ι n p hn U hU w hw Φ hsym V V₁ V₂ f T hf hT h₁ h₂
  refine ⟨f₁, f₂, T₁, T₂, hf₁, hT₁, hf₂, hT₂, ?_⟩
  change _ = _ + mixedCutoffError U w Φ V at hE
  rw [show mixedCutoffError U w Φ V = -cutoffError β c w Φ V from
    pair_mixedCutoffError β c g K P hc hK hlocal w Φ hΦ V] at hE
  simpa only [sub_eq_add_neg] using hE

end SigmaModel.Bg.Localisation

namespace SigmaModel.Bg

theorem LocalisationPair.proof : LocalisationPair.Stmt := Localisation.localisationPair_proof

end SigmaModel.Bg



