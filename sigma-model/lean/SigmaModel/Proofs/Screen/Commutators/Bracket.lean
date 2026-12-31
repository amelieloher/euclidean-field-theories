module

public import SigmaModel.Proofs.Screen.Commutators.Plane
public import SigmaModel.Proofs.Screen.Commutators.RotationWedge
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# ScreenBracket

The finite commutator sum and its two score terms at L6026–L6032.
-/

public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel
namespace ScreenCommutators

open Bg FormCalc

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev gen (b : Fin n × Fin n) := planeGen b.1 b.2
private abbrev coeff (A : Mat n) (b d : Fin n × Fin n) :=
  (A.transpose * screenComm (gen b) (gen d)).trace / 2

private theorem coeff_swap (A : Mat n) (b d : Fin n × Fin n) :
    coeff A d b = -coeff A b d := by
  have h : screenComm (gen d) (gen b) = -screenComm (gen b) (gen d) := by
    simp [screenComm, neg_sub]
  rw [show coeff A d b = _ from congrArg (fun M : Mat n => (A.transpose * M).trace / 2) h]
  simp [Matrix.trace_neg, neg_div]

private abbrev scoreAt (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (x : ι)
    (B : Mat n) (q : Config ι n) : ℝ :=
  rotScore (𝕜 := ℝ) β c g (fun i => if i = x then 1 else 0) B (ambient q)

private def rotOut (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (x y : ι) (b d : Fin n × Fin n) (q : Config ι n) (z : ι) : Amb n :=
  (if z = y then scoreAt β c g x (gen b) q • rotField (gen d) q z else 0) -
  (if z = x then scoreAt β c g y (gen d) q • rotField (gen b) q z else 0) +
  (if x = y ∧ z = x then rotField (screenComm (gen b) (gen d)) q z else 0)

private def evalRotation (q : Config ι n) (z : ι) : Mat n →ₗ[ℝ] Amb n :=
  (LinearMap.applyₗ (q z : Amb n)).comp Matrix.toEuclideanLin.toLinearMap

omit [Fintype ι] [DecidableEq ι] in
private theorem evalRotation_apply (q : Config ι n) (z : ι) (A : Mat n) :
    evalRotation q z A = rotField A q z := rfl

private def scoreLinear (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (B : Mat n) (q : Config ι n) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun f := rotScore (𝕜 := ℝ) β c g f B (ambient q)
  map_add' f h := by
    simp only [rotScore, RCLike.ofReal_real_eq_id, id_eq, Pi.add_apply]
    have e (x y : ι) :
        c x y * (f x + h x - (f y + h y)) *
            ⟪Matrix.toEuclideanLin B (ambient q x), ambient q y⟫_ℝ =
          c x y * (f x - f y) * ⟪Matrix.toEuclideanLin B (ambient q x), ambient q y⟫_ℝ +
          c x y * (h x - h y) * ⟪Matrix.toEuclideanLin B (ambient q x), ambient q y⟫_ℝ := by
      ring
    simp only [e, add_mul, sum_add_distrib]
    ring
  map_smul' a f := by
    simp only [rotScore, RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← mul_sub]
    simp_rw [mul_left_comm (c _ _) a, mul_assoc a, ← mul_sum]
    ring

private theorem sum_scoreAt (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → ℝ)
    (B : Mat n) (q : Config ι n) :
    (∑ x, f x * scoreAt β c g x B q) = rotScore (𝕜 := ℝ) β c g f B (ambient q) := by
  let L := scoreLinear β c g B q
  have hf : (∑ x, f x • (fun i => if i = x then (1 : ℝ) else 0)) = f := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, mul_ite]
  have h := congrArg L hf
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  exact h

private theorem sum_const_ite {α E : Type*} [AddCommMonoid E] (s : Finset α)
    (p : Prop) [Decidable p] (T : α → E) :
    (∑ i ∈ s, if p then T i else 0) = if p then ∑ i ∈ s, T i else 0 := by
  split_ifs <;> simp

private theorem sum_first_score (hplane : ScreenPlaneCommutators.Stmt)
    (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → ι → ℝ)
    (a : Fin n × Fin n) (hn : 3 ≤ n) (ha : a ∈ planes n) (q : Config ι n) (z : ι) :
    (∑ x, ∑ y, ∑ b ∈ planes n, ∑ d ∈ planes n, (coeff (gen a) b d * f x y) •
      (if z = y then scoreAt β c g x (gen b) q • rotField (gen d) q z else 0)) =
      screenCommScore β c g f (gen a) q z := by
  have hb := (hplane n hn a ha).1
  have he (x y : ι) (b d : Fin n × Fin n) :
      (coeff (gen a) b d * f x y) •
        (if z = y then scoreAt β c g x (gen b) q • rotField (gen d) q z else 0) =
      if z = y then (f x y * scoreAt β c g x (gen b) q) •
        (coeff (gen a) b d • evalRotation q z (gen d)) else 0 := by
    split_ifs
    · simp only [smul_smul, evalRotation_apply]
      congr 1
      ring
    · simp
  simp_rw [he, sum_const_ite, ← smul_sum]
  simp only [sum_ite_eq, mem_univ, ite_true]
  unfold screenCommScore
  rw [sum_comm]
  refine sum_congr rfl fun b hbmem => ?_
  have hh := hb b hbmem
  change (∑ d ∈ planes n, coeff (gen a) b d • gen d) = _ at hh
  simp only [← sum_smul, sum_scoreAt]
  congr 1
  simpa only [map_sum, map_smul, evalRotation_apply] using congrArg (evalRotation q z) hh

private theorem sum_same_site (hplane : ScreenPlaneCommutators.Stmt)
    (f : ι → ι → ℝ) (hf : ∀ x, f x x = 1)
    (a : Fin n × Fin n) (hn : 3 ≤ n) (ha : a ∈ planes n) (q : Config ι n) (z : ι) :
    (∑ x, ∑ y, ∑ b ∈ planes n, ∑ d ∈ planes n, (coeff (gen a) b d * f x y) •
      (if x = y ∧ z = x then rotField (screenComm (gen b) (gen d)) q z else 0)) =
      (2 * ((n : ℝ) - 2)) • rotField (gen a) q z := by
  have hb := (hplane n hn a ha).2
  simp_rw [smul_ite, smul_zero, sum_const_ite]
  simp only [ite_and, sum_ite_eq, mem_univ, ite_true, hf, mul_one]
  change (∑ b ∈ planes n, ∑ d ∈ planes n,
    coeff (gen a) b d • screenComm (gen b) (gen d)) = _ at hb
  change (∑ b ∈ planes n, ∑ d ∈ planes n, coeff (gen a) b d •
    evalRotation q z (screenComm (gen b) (gen d))) = _
  simpa only [map_sum, map_smul, evalRotation_apply] using congrArg (evalRotation q z) hb

omit [DecidableEq ι] in
private theorem sum_swapped {F : Type*} [AddCommMonoid F]
    (H : ι → ι → (Fin n × Fin n) → (Fin n × Fin n) → F) :
    (∑ x, ∑ y, ∑ b ∈ planes n, ∑ d ∈ planes n, H y x d b) =
      ∑ x, ∑ y, ∑ b ∈ planes n, ∑ d ∈ planes n, H x y b d := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

private theorem sum_rotOut (hplane : ScreenPlaneCommutators.Stmt)
    (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → ι → ℝ)
    (hf : ∀ x, f x x = 1) (hs : ∀ x y, f x y = f y x)
    (a : Fin n × Fin n) (hn : 3 ≤ n) (ha : a ∈ planes n) (q : Config ι n) (z : ι) :
    (1 / 2 : ℝ) • (∑ x, ∑ y, ∑ b ∈ planes n, ∑ d ∈ planes n,
      (coeff (gen a) b d * f x y) • rotOut β c g x y b d q z) =
      ((n : ℝ) - 2) • rotField (gen a) q z + screenCommScore β c g f (gen a) q z := by
  let H (x y : ι) (b d : Fin n × Fin n) := (coeff (gen a) b d * f x y) •
    (if z = y then scoreAt β c g x (gen b) q • rotField (gen d) q z else 0)
  have hswap (x y : ι) (b d : Fin n × Fin n) :
      (coeff (gen a) b d * f x y) •
        (if z = x then scoreAt β c g y (gen d) q • rotField (gen b) q z else 0) =
      -H y x d b := by
    simp only [H, coeff_swap (gen a) d b, hs y x, neg_mul, neg_smul]
  simp only [rotOut, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, hswap,
    sum_neg_distrib, sum_swapped H]
  rw [sum_first_score hplane β c g f a hn ha q z]
  rw [sum_same_site hplane f hf a hn ha q z]
  module

private def arrLinear (p : ℕ) : (Idx ι n p → ℝ) →ₗ[ℝ] Arr ℝ ι n p where
  toFun := arr
  map_add' A B := by
    ext I
    simp [arr, mul_add]
  map_smul' a A := by
    ext I
    simp [arr, mul_left_comm]

private def pack {p : ℕ} (W : Config ι n → Idx ι n p → ℝ)
    (hW : ∀ I, Continuous (fun q => W q I)) : C(Config ι n, Arr ℝ ι n p) :=
  ⟨fun q => arr (W q), by
    refine Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Idx ι n p => ℝ))
      (continuous_pi fun I => ?_)
    exact continuous_const.mul (hW I)⟩

omit [DecidableEq ι] in
private theorem pack_apply {p : ℕ} (W : Config ι n → Idx ι n p → ℝ) (hW) (q : Config ι n) :
    pack W hW q = arrLinear p (W q) := rfl

private def continuousClass (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (p : ℕ) :
    C(Config ι n, Arr ℝ ι n p) →ₗ[ℝ] FormSp ℝ ν p :=
  (formSpace ℝ ν p).orthogonalProjectionOnto.toLinearMap.comp
    (ContinuousMap.toLp 2 ν ℝ).toLinearMap

omit [DecidableEq ι] in
private theorem continuousClass_eq (ν : Measure (Config ι n)) [IsFiniteMeasure ν] {p : ℕ}
    (V : C(Config ι n, Arr ℝ ι n p)) (W : Config ι n → Idx ι n p → ℝ)
    (h : ∀ q, V q = arr (W q)) : continuousClass ν p V = cls ν W := by
  have he : (⇑V) = fun q => arr (W q) := funext h
  have hV : Continuous (fun q => arr (W q)) := he ▸ V.continuous
  have hm := hV.memLp_of_hasCompactSupport (p := 2) (μ := ν) (HasCompactSupport.of_compactSpace _)
  unfold cls
  rw [dite_eq_left hm]
  apply congrArg ((formSpace ℝ ν p).orthogonalProjectionOnto)
  apply Lp.ext
  have hh : (⇑V) =ᵐ[ν] fun q => arr (W q) := Filter.Eventually.of_forall h
  exact (ContinuousMap.coeFn_toLp ν V).trans (hh.trans (MemLp.coeFn_toLp hm).symm)

private theorem continuousMap_sum_eval {α E T : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset T) (W : T → C(α, E)) (q : α) :
    (∑ k ∈ s, W k) q = ∑ k ∈ s, W k q :=
  by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hk ih => simp [ih]

private theorem amb_sum_eval {α : Type*} (s : Finset α) (W : α → Amb n) (i : Fin n) :
    (∑ k ∈ s, W k) i = ∑ k ∈ s, W k i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => simp [PiLp.add_apply, ih]

private theorem assemble (hplane : ScreenPlaneCommutators.Stmt)
    (hwedge : ScreenRotationWedgeDivergence.Stmt)
    (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → ι → ℝ)
    (a : Fin n × Fin n) (hn : 3 ≤ n) (hc : ∀ x y, c x y = c y x)
    (hf : ∀ x, f x x = 1) (hs : ∀ x y, f x y = f y x) (ha : a ∈ planes n)
    [IsFiniteMeasure (expLaw (pairPotential β c g))]
    (hW : ∀ x y (b d : Fin n × Fin n) I,
      Continuous (fun q : Config ι n => screenRotationWedge x y (gen b) (gen d) q I))
    (hZ : ∀ x y b d z, Continuous (fun q => rotOut β c g x y b d q z)) :
    let ν := expLaw (pairPotential β c g)
    GraphAdjoint (extGraph ℝ ν (fun _ => 1) 1) (cls ν (screenCommForm f (gen a)))
      (oneCls ℝ ν fun q z =>
        ((n : ℝ) - 2) • rotField (gen a) q z + screenCommScore β c g f (gen a) q z) := by
  let ν := expLaw (pairPotential β c g)
  let W x y b d := pack (screenRotationWedge x y (gen b) (gen d)) (hW x y b d)
  let Z x y b d := pack (fun q => oneArr (fun z i => rotOut β c g x y b d q z i))
    (fun I => Continuous.comp (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ)
      (I 0).2) (hZ x y b d (I 0).1))
  let k x y b d := coeff (gen a) b d * f x y
  let TW := (1 / 2 : ℝ) • ∑ x, ∑ y, ∑ b ∈ planes n, ∑ d ∈ planes n,
    k x y b d • W x y b d
  let TZ := (1 / 2 : ℝ) • ∑ x, ∑ y, ∑ b ∈ planes n, ∑ d ∈ planes n,
    k x y b d • Z x y b d
  have hTW : continuousClass ν 2 TW = cls ν (screenCommForm f (gen a)) := by
    apply continuousClass_eq
    intro q
    simp only [TW, W, ContinuousMap.smul_apply, continuousMap_sum_eval, pack_apply,
      ← map_smul, ← map_sum]
    change arrLinear 2 _ = arrLinear 2 (screenCommForm f (gen a) q)
    apply congrArg (arrLinear 2)
    funext I
    simp only [k, screenCommForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hTZ : continuousClass ν 1 TZ = oneCls ℝ ν (fun q z =>
      ((n : ℝ) - 2) • rotField (gen a) q z + screenCommScore β c g f (gen a) q z) := by
    unfold oneCls
    apply continuousClass_eq
    intro q
    have hZeval (x y : ι) (b d : Fin n × Fin n) :
        Z x y b d q = arrLinear 1 (fun I => rotOut β c g x y b d q (I 0).1 (I 0).2) := rfl
    simp only [TZ, ContinuousMap.smul_apply, continuousMap_sum_eval, hZeval,
      ← map_smul, ← map_sum]
    change arrLinear 1 _ = arrLinear 1 _
    apply congrArg (arrLinear 1)
    funext I
    have h := congrArg (fun v : Amb n => v (I 0).2)
      (sum_rotOut hplane β c g f hf hs a hn ha q (I 0).1)
    simpa only [k, Finset.sum_apply, Pi.smul_apply, oneArr, PiLp.smul_apply, PiLp.add_apply,
      amb_sum_eval, RCLike.ofReal_real_eq_id, id_eq] using h
  change GraphAdjoint (extGraph ℝ ν (fun _ => 1) 1) _ _
  rw [← hTW, ← hTZ]
  intro w hw
  let LZ : FormSp ℝ ν 1 →ₗ[ℝ] ℝ := (innerₗ (FormSp ℝ ν 1)).flip w.fst
  let LW : FormSp ℝ ν 2 →ₗ[ℝ] ℝ := (innerₗ (FormSp ℝ ν 2)).flip w.snd
  change LZ (continuousClass ν 1 TZ) = LW (continuousClass ν 2 TW)
  simp only [TW, TZ, map_sum, map_smul, smul_eq_mul]
  apply congrArg ((1 / 2 : ℝ) * ·)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun b hb => sum_congr rfl fun d hd => ?_
  have hw' := hwedge ι n β c g hn hc x y b d hb hd w hw
  have hW' : continuousClass ν 2 (W x y b d) = cls ν (screenRotationWedge x y (gen b) (gen d)) :=
    continuousClass_eq ν _ _ fun _ => rfl
  have hZ' : continuousClass ν 1 (Z x y b d) = oneCls ℝ ν (rotOut β c g x y b d) :=
    continuousClass_eq ν _ _ fun _ => rfl
  rw [hW', hZ']
  exact congrArg (k x y b d * ·) hw'

private theorem rotOut_continuous (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (x y : ι) (b d : Fin n × Fin n) (z : ι) :
    Continuous (fun q => rotOut β c g x y b d q z) := by
  have hS (t : ι) (B : Mat n) : Continuous (fun q => scoreAt β c g t B q) :=
    (rotScore_continuous β c g _ B).comp Bg.Codifferential.continuous_ambient
  have hR (B : Mat n) := rotField_continuous (ι := ι) B z
  unfold rotOut
  refine Continuous.add (Continuous.sub ?_ ?_) ?_
  · split_ifs
    · exact (hS x (gen b)).smul (hR (gen d))
    · exact continuous_const
  · split_ifs
    · exact (hS y (gen d)).smul (hR (gen b))
    · exact continuous_const
  · split_ifs
    · exact hR (screenComm (gen b) (gen d))
    · exact continuous_const

end
end ScreenCommutators

open ScreenCommutators

theorem ScreenBracket.proof : ScreenBracket.Stmt := by
  intro ι _ _ n β c g f a hn _ hc hf hs ha
  let := Bg.Codifferential.finite_expLaw (pairPotential_smooth β c g).continuous
  exact assemble ScreenPlaneCommutators.proof ScreenRotationWedgeDivergence.proof
    β c g f a hn hc hf hs ha
    (fun x y b d I => rotationWedge_continuous x y (gen b) (gen d) I)
    (fun x y b d z => rotOut_continuous β c g x y b d z)

end SigmaModel
