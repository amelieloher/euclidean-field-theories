module

public import Phi44.Defs.S8a.Tensor
public import Phi44.Proofs.S8b.Coef.ShortestLift
public import Phi44.Proofs.S7.Ref.ProfileFourier
import Phi44.Proofs.S7.Capacity.Weighted
import Phi44.Proofs.S7.RefZ4Limit.Periodize

/-!
# Lifting a lattice-symmetric kernel

The signed shortest lifts implement the averaging in paper lines 1671–1673
and 1997. Reflecting a coordinate away from an endpoint permutes residues
with equal coefficients. At an endpoint it splits the coefficient between
the two choices of shortest representative.
-/

open Matrix Finset Complex
open scoped Matrix

namespace Phi44.Proofs.JContract2

variable {N : ℕ} [NeZero N]

@[expose] public def signed {A : Type*} [Neg A] (e : Fin 4 → Bool) (z : Fin 4 → A) : Fin 4 → A :=
  fun i => if e i = true then -z i else z i

omit [NeZero N] in
private theorem signed_row (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hF : MatrixLatticeSymmetric F) (e : Fin 4 → Bool) (y : TorusSite N) :
    F 0 (signed e y) = F 0 y := by
  classical
  have H (s : Finset (Fin 4)) : F 0 (fun i => if i ∈ s then -y i else y i) = F 0 y := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [← ih]
      convert hF.2 i 0 (fun j => if j ∈ s then -y j else y j) using 2
      · simp
      · funext j
        by_cases hj : j = i
        · subst j
          simp [hi]
        · simp [hj]
  rw [show signed e y = fun i => if i ∈ univ.filter (fun j => e j) then -y i else y i by
    funext i
    cases h : e i <;> simp [signed, h]]
  exact H _

private theorem signed_involutive {A : Type*} [InvolutiveNeg A] (e : Fin 4 → Bool) :
    Function.Involutive (signed (A := A) e) := by
  intro z
  funext i
  cases h : e i <;> simp [signed, h]

omit [NeZero N] in
private theorem reduce_signed_lift (e : Fin 4 → Bool) (y : TorusSite N) :
    coef_reduce N (signed e (torusLift y)) = signed e y := by
  funext i
  cases h : e i <;> simp [signed, h, coef_reduce, torusLift]

private theorem signed_norm (e : Fin 4 → Bool) (z : Site) :
    siteNorm (signed e z) = siteNorm z := by
  unfold siteNorm
  congr 1
  apply sum_congr rfl
  intro i _
  cases h : e i <;> simp [signed, h]

private theorem norm_lift (y : TorusSite N) : siteNorm (torusLift y) = torusDist 0 y := by
  unfold siteNorm torusDist
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, capacity_cdist_valMinAbs, zero_sub, ZMod.natAbs_valMinAbs_neg]
  rw [torusLift, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]

/-- The signed shortest-lift atoms, with the discrete symmetries shared equally. -/
@[expose] public noncomputable def liftKernel
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (z : Site) : ℝ :=
  ∑ e : Fin 4 → Bool, ∑ y : TorusSite N,
    if z = signed e (torusLift y) then (16 : ℝ)⁻¹ * F 0 y else 0

/-- The finite signed-lift formula defines the action of the lifted kernel. -/
public theorem lift_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (g : Site → E) :
    HasSum (fun z => liftKernel F z • g z)
      (∑ e : Fin 4 → Bool, ∑ y : TorusSite N, ((16 : ℝ)⁻¹ * F 0 y) • g (signed e (torusLift y))) := by
  have h (e : Fin 4 → Bool) (y : TorusSite N) :
      HasSum (fun z : Site => (if z = signed e (torusLift y) then (16 : ℝ)⁻¹ * F 0 y else 0) • g z)
        (((16 : ℝ)⁻¹ * F 0 y) • g (signed e (torusLift y))) := by
    refine (hasSum_ite_eq (signed e (torusLift y)) _).congr_fun fun z => ?_
    by_cases hz : z = signed e (torusLift y)
    · simp [hz]
    · simp [hz]
  simpa only [liftKernel, sum_smul] using
    (hasSum_sum fun e _ => hasSum_sum fun y _ => h e y)

/-- The weighted mass of the shortest lift is bounded by the original row norm. -/
public theorem lift_weighted
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) {r ε : ℝ}
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε) :
    Summable (fun z => Real.exp (r * siteNorm z) * |liftKernel F z|) ∧
      ∑' z, Real.exp (r * siteNorm z) * |liftKernel F z| ≤ ε := by
  have h := lift_pairing (fun x y => |F x y|) (fun z => Real.exp (r * siteNorm z))
  simp only [signed_norm, norm_lift, smul_eq_mul, mul_assoc, ← mul_sum,
    sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    show (2 : ℕ)^4 = 16 by decide, nsmul_eq_mul] at h
  have h' : HasSum (fun z => liftKernel (fun x y => |F x y|) z * Real.exp (r * siteNorm z))
      (∑ y, Real.exp (r * torusDist 0 y) * |F 0 y|) := by
    convert h using 1
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (16 : ℝ) ≠ 0), one_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hb (z : Site) : Real.exp (r * siteNorm z) * |liftKernel F z| ≤
      liftKernel (fun x y => |F x y|) z * Real.exp (r * siteNorm z) := by
    rw [mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold liftKernel
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
    split_ifs <;> simp [abs_mul]
  have hs := h'.summable.of_nonneg_of_le (fun _ => by positivity) hb
  exact ⟨hs, (hs.tsum_le_tsum hb h'.summable).trans (h'.tsum_eq.trans_le hF)⟩

private theorem period_atom {M : ℕ} [NeZero M] (z w : Site) (a : ℝ) :
    HasSum (fun v : Site => if z + (M : ℤ) • v = w then a else 0)
      (if coef_reduce M z = coef_reduce M w then a else 0) := by
  classical
  by_cases h : coef_reduce M z = coef_reduce M w
  · have hd (i : Fin 4) : (M : ℤ) ∣ w i - z i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      exact sub_eq_zero.mpr (congrFun h i).symm
    choose v hv using hd
    have he : z + (M : ℤ) • v = w := by
      funext i
      change z i + (M : ℤ) * v i = w i
      linarith only [hv i]
    rw [ite_eq_left h]
    refine (hasSum_ite_eq v a).congr_fun fun u => ?_
    simp only [← he, (refZ4_period_injective M z).eq_iff]
  · rw [ite_eq_right h]
    refine hasSum_zero.congr_fun fun v => ?_
    have hne : z + (M : ℤ) • v ≠ w := by
      intro he
      apply h
      funext i
      have hi := congrArg (fun w : Site => (w i : ZMod M)) he
      simpa only [coef_reduce, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] using hi
    rw [ite_eq_right hne]

/-- Periodization of the lift onto any finite side. -/
@[expose] public noncomputable def liftPeriod (M : ℕ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) :
    Matrix (TorusSite M) (TorusSite M) ℝ :=
  fun x y => ∑ e : Fin 4 → Bool, ∑ a : TorusSite N,
    if y - x = coef_reduce M (signed e (torusLift a)) then (16 : ℝ)⁻¹ * F 0 a else 0

/-- Each residue class of the lift has the indicated finite sum. -/
public theorem lift_periodize {M : ℕ} [NeZero M] (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (u v : Site) :
    HasSum (fun w : Site => liftKernel F (v - (u + (M : ℤ) • w)))
      (liftPeriod M F (coef_reduce M u) (coef_reduce M v)) := by
  have H (e : Fin 4 → Bool) (a : TorusSite N) :=
    ((Equiv.neg Site).hasSum_iff.mpr (period_atom (M := M) (v - u)
      (signed e (torusLift a)) ((16 : ℝ)⁻¹ * F 0 a)))
  have he (w : Site) : v - (u + (M : ℤ) • w) = v - u + (M : ℤ) • -w := by
    rw [smul_neg]
    abel
  have hred : coef_reduce M (v - u) = coef_reduce M v - coef_reduce M u := by
    funext i
    exact Int.cast_sub _ _
  simpa only [he, liftKernel, liftPeriod, hred, Function.comp_apply, Equiv.neg_apply] using
    (hasSum_sum fun e _ => hasSum_sum fun a _ => H e a)

/-- Periodizing the shortest lift back onto its original torus recovers the kernel. -/
public theorem lift_period_original (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (ht : MatrixTranslationInvariant F) (hs : MatrixLatticeSymmetric F) :
    liftPeriod N F = F := by
  classical
  ext x y
  have ht' : F 0 (y - x) = F x y := by
    simpa only [zero_add, sub_add_cancel] using (ht x 0 (y - x)).symm
  rw [← ht']
  change (∑ e : Fin 4 → Bool, ∑ a : TorusSite N,
      if y - x = coef_reduce N (signed e (torusLift a)) then (16 : ℝ)⁻¹ * F 0 a else 0) = _
  simp only [reduce_signed_lift]
  have hh (e : Fin 4 → Bool) :
      (∑ a : TorusSite N, if y - x = signed e a then (16 : ℝ)⁻¹ * F 0 a else 0) =
        (16 : ℝ)⁻¹ * F 0 (y - x) := by
    let equiv := (signed_involutive (A := ZMod N) e).toPerm _
    rw [← Equiv.sum_comp equiv (fun a => if y - x = signed e a then (16 : ℝ)⁻¹ * F 0 a else 0)]
    change (∑ a : TorusSite N,
      if y - x = signed e (signed e a) then (16 : ℝ)⁻¹ * F 0 (signed e a) else 0) = _
    have he (a : TorusSite N) : signed e (signed e a) = a := signed_involutive e a
    simp only [he, signed_row F hs, sum_ite_eq, mem_univ, ite_true]
  simp only [hh, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    show (2 : ℕ)^4 = 16 by decide, nsmul_eq_mul]
  norm_num
  ring

end Phi44.Proofs.JContract2
