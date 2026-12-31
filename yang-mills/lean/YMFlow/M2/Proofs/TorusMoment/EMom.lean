module

public import YMFlow.M2.Proofs.TorusMoment.EKey
import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Torus.Torus01

/-!
# The key lemma: vanishing second moment of `D²E_X` for small `X`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

theorem T2_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (a b : ℝ) (A B : E) :
    T ![a • A, b • B] = a * b * T ![A, B] := by
  have h := T.map_smul_univ (fun i => (![a, b] : Fin 2 → ℝ) i) ![A, B]
  have e1 : (fun i => (![a, b] : Fin 2 → ℝ) i • (![A, B] : Fin 2 → E) i) = ![a • A, b • B] := by
    funext i; fin_cases i <;> rfl
  rw [e1] at h
  rw [h, Fin.prod_univ_two, smul_eq_mul]
  rfl

theorem hessE_fieldOf (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) (ξ : Lie N)
    (p q : Pt (Torus L) → ℝ) :
    hessE d X ![fieldOf ξ p, fieldOf ξ q] = ∑ t : Pt (Torus L), ∑ y : Pt (Torus L),
      p t * q y * hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) ξ, atLink ((y, (1 : Dir)) : Link (Torus L)) ξ] := by
  rw [fieldOf_eq_sum, fieldOf_eq_sum, Lib.OneStep.map_sum_two]
  simp only [T2_smul]

theorem cabs_lift {X : Finset (Link (Torus L))} {e₀ : Link (Torus L)} (hX : 10 * sdiam X ≤ (L : ℕ))
    (he₀ : e₀ ∈ X) {t y : Pt (Torus L)} (ht : ((t, (1 : Dir)) : Link (Torus L)) ∈ X)
    (hy : ((y, (1 : Dir)) : Link (Torus L)) ∈ X) :
    ((CoordAbs.cabs ((y - t) 0) : ℕ) : ℝ) ^ 2 =
      (((Lib.Torus.liftBase e₀.1 y 0 : ℤ) : ℝ) - ((Lib.Torus.liftBase e₀.1 t 0 : ℤ) : ℝ)) ^ 2 := by
  have e1 := (Lib.Torus.natAbs_liftBase_le e₀.1 y 0).trans (pdist_le_sdiam hy he₀)
  have e2 := (Lib.Torus.natAbs_liftBase_le e₀.1 t 0).trans (pdist_le_sdiam ht he₀)
  have hd : ((Lib.Torus.liftBase e₀.1 y 0 - Lib.Torus.liftBase e₀.1 t 0 : ℤ) : Torus L) = (y - t) 0 := by
    push_cast
    rw [Lib.Torus.cast_liftBase, Lib.Torus.cast_liftBase, Pi.sub_apply]
    ring
  have hL : 0 < (L : ℕ) := L.pos
  haveI : NeZero (L : ℕ) := ⟨hL.ne'⟩
  have hv : (((Lib.Torus.liftBase e₀.1 y 0 - Lib.Torus.liftBase e₀.1 t 0 : ℤ) : Torus L)).valMinAbs =
      Lib.Torus.liftBase e₀.1 y 0 - Lib.Torus.liftBase e₀.1 t 0 := by
    apply Lib.Torus.valMinAbs_intCast_of_mem
    · omega
    · omega
  show (((ZMod.valMinAbs ((y - t) 0)).natAbs : ℕ) : ℝ) ^ 2 = _
  rw [← hd, hv, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  push_cast
  ring

theorem isAffine_lift (X : Finset (Link (Torus L))) (e₀ : Link (Torus L)) (ξ : Lie N) :
    IsAffineLift e₀ (Lib.Taylor.restrX X (fieldOf ξ fun x => ((Lib.Torus.liftBase e₀.1 x 0 : ℤ) : ℝ))) := by
  refine ⟨0, fun i k => if i = (1 : Dir) ∧ k = 0 then ξ else 0, fun e => ?_⟩
  simp only [Lib.Taylor.restrX, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, fieldOf,
    Pi.zero_apply, zero_add]
  by_cases h : e.1.2 = 1
  · rw [if_pos h, Finset.sum_eq_single (0 : Dir)]
    · rw [if_pos ⟨h, rfl⟩]; rfl
    · intro k _ hk; rw [if_neg (fun h' => hk h'.2), smul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h, zero_smul]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    rw [if_neg (fun h' => h h'.1), smul_zero]

/-- **The key lemma**: for `10 diam X ≤ P` and `P ≥ 4`,
`Σ_{t,y} |y_1 - t_1|² D²E_X(0)[ξδ_{(t,2)}, ξδ_{(y,2)}] = 0`. -/
theorem key_moment (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (hP : 4 ≤ (L : ℕ)) (hX : 10 * sdiam X ≤ (L : ℕ)) (ξ : Lie N) :
    ∑ t : Pt (Torus L), ∑ y : Pt (Torus L), ((CoordAbs.cabs ((y - t) 0) : ℕ) : ℝ) ^ 2 *
      hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) ξ, atLink ((y, (1 : Dir)) : Link (Torus L)) ξ] = 0 := by
  by_cases hne : X.Nonempty
  swap
  · refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun y _ => ?_
    have ht : ((t, (1 : Dir)) : Link (Torus L)) ∉ X := fun h => hne ⟨_, h⟩
    rw [(hessE_notMem d X _ ht ξ _).2, mul_zero]
  obtain ⟨e₀, he₀⟩ := hne
  set u : Pt (Torus L) → ℝ := fun x => ((Lib.Torus.liftBase e₀.1 x 0 : ℤ) : ℝ)
  set T := fun t y : Pt (Torus L) =>
    hessE d X ![atLink ((t, (1 : Dir)) : Link (Torus L)) ξ, atLink ((y, (1 : Dir)) : Link (Torus L)) ξ]
  have h1 : ∀ t y : Pt (Torus L), ((CoordAbs.cabs ((y - t) 0) : ℕ) : ℝ) ^ 2 * T t y =
      ((fun _ => (1 : ℝ)) t * (fun x => u x ^ 2) y - 2 * (u t * u y) +
        (fun x => u x ^ 2) t * (fun _ => (1 : ℝ)) y) * T t y := by
    intro t y
    by_cases ht : ((t, (1 : Dir)) : Link (Torus L)) ∈ X
    · by_cases hy : ((y, (1 : Dir)) : Link (Torus L)) ∈ X
      · rw [cabs_lift hX he₀ ht hy]; ring
      · have : T t y = 0 := (hessE_notMem d X _ hy ξ _).1
        rw [this, mul_zero, mul_zero]
    · have : T t y = 0 := (hessE_notMem d X _ ht ξ _).2
      rw [this, mul_zero, mul_zero]
  simp only [T] at h1
  simp only [h1, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA : hessE d X ![fieldOf ξ u, fieldOf ξ u] = 0 := by
    rw [hessE_eq_derivX]
    exact d.E_affine X hX e₀ he₀ _ _ (isAffine_lift X e₀ ξ) (isAffine_lift X e₀ ξ)
  have hG := hess_zero_of_indep (Lib.Taylor.contDiffAt_E d X) (fieldOf ξ fun x => u x ^ 2)
    (fieldOf ξ fun _ => 1) (E_gauge_shift d X hP hX he₀ ξ _)
  rw [hessE_fieldOf] at hA
  have hG1 : hessE d X ![fieldOf ξ fun x => u x ^ 2, fieldOf ξ fun _ => 1] = 0 := hG.1
  have hG2 : hessE d X ![fieldOf ξ fun _ => 1, fieldOf ξ fun x => u x ^ 2] = 0 := hG.2
  rw [hessE_fieldOf] at hG1 hG2
  have e2 : ∑ t : Pt (Torus L), ∑ y : Pt (Torus L), 2 * (u t * u y) * T t y =
      2 * ∑ t : Pt (Torus L), ∑ y : Pt (Torus L), u t * u y * T t y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  simp only [T] at e2 hA
  rw [e2, hA, hG1, hG2]
  ring

end YMFlow.M2.Proofs.TorusMoment
