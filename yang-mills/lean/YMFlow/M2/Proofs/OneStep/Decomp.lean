module

public import YMFlow.M2.Statements.Common
public import YMFlow.Paper.Defs.S9
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# p.onestep, the first term of (e.onestep) in the coordinates `B`

The first term of (e.onestep) is `𝓡_{m+1}((β_{m+1}/β_m)^{1/2}B)` (04:180). With `r = (β_{m+1}/β_m)^{1/2}`
and `s = β_m^{-1/2}` we have `β_{m+1}^{-1/2} r = s`, so the terms of `𝓡_{m+1}` at `rB` are those of
`S̄_{m+1}(exp(sB))` (`Flow.sbarTerm` at the scale `s`, the first term of `Ψ`) and the terms
`-β_{m+1}^{1-h} W_{m+1,h}(exp(sB))` (09:477-481, (e.gsplit)). The derivative of order `l` of `A ↦ f(rA)` is
`r^l` times that of `f` (`dirDeriv_comp_smul`), which is the factor `(β_{m+1}/β_m)^{l/2}` of
`onestepDerivZ`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The derivatives of `A ↦ f(rA)`**: `D^l[f(r·)](B) = r^l D^lf(rB)`, for `r ≠ 0` (no smoothness needed:
the slice is composed with the linear isomorphism `t ↦ rt`). -/
theorem dirDeriv_comp_smul (f : Field ℤ (Lie N) → ℝ) {r : ℝ} (hr : r ≠ 0) (B : Field ℤ (Lie N)) {l : ℕ}
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    dirDeriv (fun A => f (r • A)) B es Xs = r ^ l * dirDeriv f (r • B) es Xs := by
  unfold dirDeriv
  let g : (Fin l → ℝ) ≃L[ℝ] (Fin l → ℝ) :=
    (LinearEquiv.smulOfNeZero ℝ (Fin l → ℝ) r hr).toContinuousLinearEquiv
  have hg : ∀ t, g t = r • t := fun _ => rfl
  set G : (Fin l → ℝ) → ℝ := fun t => f (r • B + ∑ i, t i • atLink (es i) (Xs i)) with hG
  have hc : (fun t : Fin l → ℝ => f (r • (B + ∑ i, t i • atLink (es i) (Xs i)))) = G ∘ g := by
    funext t
    simp only [Function.comp_apply, hg, hG, smul_add, Finset.smul_sum, smul_smul, Pi.smul_apply,
      smul_eq_mul]
  rw [hc]
  have h1 := g.iteratedFDerivWithin_comp_right G uniqueDiffOn_univ (Set.mem_univ (g 0)) l
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h1
  rw [h1, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h2 : (fun i : Fin l => (g : (Fin l → ℝ) →L[ℝ] (Fin l → ℝ)) (Pi.single i 1)) =
      fun i => r • (Pi.single i 1 : Fin l → ℝ) := by
    funext i
    exact hg _
  rw [h2, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_zero]

/-- The derivatives of `c f`: `D^l[c f] = c D^lf` (no smoothness needed). -/
theorem dirDeriv_const_mul (f : Field ℤ (Lie N) → ℝ) (c : ℝ) (B : Field ℤ (Lie N)) {l : ℕ}
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    dirDeriv (fun A => c * f A) B es Xs = c * dirDeriv f B es Xs := by
  unfold dirDeriv
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · rw [iteratedFDeriv_const_of_ne hl.ne']
      rfl
  · let g : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv
    have hg : ∀ x, g x = c * x := fun _ => rfl
    have hcomp : (fun t : Fin l → ℝ => c * f (B + ∑ i, t i • atLink (es i) (Xs i))) =
        g ∘ fun t => f (B + ∑ i, t i • atLink (es i) (Xs i)) := by
      funext t
      exact (hg _).symm
    rw [hcomp, g.iteratedFDeriv_comp_left]
    exact hg _

/-- `β_{m+1}^{-1/2} (β_{m+1}/β_m)^{1/2} = β_m^{-1/2}`. -/
theorem rpow_scale {β₀ β₁ : ℝ} (h₀ : 0 < β₀) (h₁ : 0 < β₁) :
    β₁ ^ (-(1 : ℝ) / 2) * (β₁ / β₀) ^ ((1 : ℝ) / 2) = β₀ ^ (-(1 : ℝ) / 2) := by
  rw [Real.div_rpow h₁.le h₀.le, neg_div, Real.rpow_neg h₁.le, Real.rpow_neg h₀.le]
  have : 0 < β₁ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos h₁ _
  have : 0 < β₀ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos h₀ _
  field_simp

/-- A summable family on a finite set times a type: summable, and the sum is the iterated sum. -/
theorem hasSum_fintype_prod {α β : Type*} [Fintype α] [DecidableEq α] (g : α × β → ℝ)
    (hg : ∀ a, Summable fun b => g (a, b)) : HasSum g (∑ a, ∑' b, g (a, b)) := by
  have h1 : ∀ a, HasSum (fun p : α × β => if p.1 = a then g p else 0) (∑' b, g (a, b)) := by
    intro a
    have hinj : Function.Injective fun b : β => (a, b) := fun b b' h => (Prod.mk.inj h).2
    refine (hinj.hasSum_iff ?_).1 ?_
    · rintro ⟨a', b⟩ hp
      by_cases ha : a' = a
      · exact absurd ⟨b, by rw [ha]⟩ hp
      · simp [ha]
    · simpa [Function.comp_def] using (hg a).hasSum
  have h2 := hasSum_sum (s := Finset.univ) fun a _ => h1 a
  convert h2 using 1
  funext p
  rw [Finset.sum_ite_eq]
  simp

/-- `r^l = (β_{m+1}/β_m)^{l/2}` for `r = (β_{m+1}/β_m)^{1/2}`. -/
theorem rpow_half_pow {x : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    (x ^ ((1 : ℝ) / 2)) ^ l = x ^ ((l : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

section Terms

variable (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
  (W : Fin (q + 1) → LocalAction N c Cj)

/-- `β_{m+1}^{-1/2} (rA) = sA`. -/
theorem scale_smul (h₀ : 0 < F.βs m) (h₁ : 0 < F.βs (m + 1)) (A : Field ℤ (Lie N)) :
    F.βs (m + 1) ^ (-(1 : ℝ) / 2) • ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • A) =
      F.βs m ^ (-(1 : ℝ) / 2) • A := by
  rw [smul_smul, rpow_scale h₀ h₁]

/-- The terms `β_{m+1} a'_Y ∘ θ_x` of `𝓡_{m+1}` at `rB` are those of `S̄_{m+1}(exp(sB))`. -/
theorem remTerm_succ_inl (h₀ : 0 < F.βs m) (h₁ : 0 < F.βs (m + 1)) (t : Pt ℤ × Finset (Link ℤ)) :
    (fun A => F.remTerm (m + 1) hm1 q W (Sum.inl t) ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • A)) =
      F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inl t) := by
  funext A
  simp only [Flow.remTerm, Flow.sbarTerm, scale_smul F h₀ h₁]

/-- The terms `E_X` of `𝓡_{m+1}` at `rB` are those of `S̄_{m+1}(exp(sB))`. -/
theorem remTerm_succ_inr_inl (h₀ : 0 < F.βs m) (h₁ : 0 < F.βs (m + 1))
    (x : (PointSym × {X : Finset (Link (Torus (F.side (m + 1)))) // F.Retained (m + 1) X}) ×
      (Link (Torus (F.side (m + 1))) × Pt ℤ)) :
    (fun A => F.remTerm (m + 1) hm1 q W (Sum.inr (Sum.inl x))
        ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • A)) =
      F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr x) := by
  funext A
  obtain ⟨⟨σ, X⟩, e₀, y⟩ := x
  simp only [Flow.remTerm, Flow.sbarTerm, scale_smul F h₀ h₁]

/-- The terms `-β_{m+1}^{1-h} a^{(h)}_Y ∘ θ_x` of `𝓡_{m+1}` at `rB` (09:480). -/
theorem remTerm_succ_inr_inr (h₀ : 0 < F.βs m) (h₁ : 0 < F.βs (m + 1))
    (ht : Fin (q + 1) × (Pt ℤ × Finset (Link ℤ))) :
    (fun A => F.remTerm (m + 1) hm1 q W (Sum.inr (Sum.inr ht))
        ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • A)) =
      fun A => (-F.βs (m + 1) ^ ((1 : ℝ) - ht.1)) *
        (W ht.1).a ht.2.2 (translate ht.2.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))) := by
  funext A
  obtain ⟨h, t⟩ := ht
  simp only [Flow.remTerm, scale_smul F h₀ h₁, neg_mul]

/-- **The first term of `onestepDerivZ`** (04:180, (e.gsplit) 09:477-481): `(β_{m+1}/β_m)^{l/2}` times the
termwise derivative of `𝓡_{m+1}` at `rB` is the termwise derivative of `S̄_{m+1}(exp(sB))` minus
`Σ_h β_{m+1}^{1-h}` times the termwise derivative of `W_h(exp(sB))`, when these two sums converge. -/
theorem first_term_eq (h₀ : 0 < F.βs m) (h₁ : 0 < F.βs (m + 1)) {l : ℕ} (B : Field ℤ (Lie N))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (hS : Summable fun i => dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs)
    (hW : ∀ h : Fin (q + 1), Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      dirDeriv (fun A => (W h).a t.2 (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)))) B es Xs) :
    (F.βs (m + 1) / F.βs m) ^ ((l : ℝ) / 2) *
        ∑' i, dirDeriv (F.remTerm (m + 1) hm1 q W i) ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B) es Xs =
      (∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs) -
        ∑ h : Fin (q + 1), F.βs (m + 1) ^ ((1 : ℝ) - h) * ∑' t : Pt ℤ × Finset (Link ℤ),
          dirDeriv (fun A => (W h).a t.2 (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)))) B es Xs := by
  classical
  have hr0 : (F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos h₁ h₀) _).ne'
  rw [← rpow_half_pow (div_pos h₁ h₀).le, ← tsum_mul_left]
  have hterm : ∀ i : F.RemIdx (m + 1) q,
      ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2)) ^ l *
          dirDeriv (F.remTerm (m + 1) hm1 q W i) ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • B) es Xs =
        dirDeriv (fun A => F.remTerm (m + 1) hm1 q W i ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • A))
          B es Xs :=
    fun i => (dirDeriv_comp_smul _ hr0 B es Xs).symm
  rw [tsum_congr hterm]
  obtain ⟨d, hd⟩ : ∃ d : F.RemIdx (m + 1) q → ℝ, d = fun i =>
      dirDeriv (fun A => F.remTerm (m + 1) hm1 q W i ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • A))
        B es Xs := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin (q + 1) × (Pt ℤ × Finset (Link ℤ)) → ℝ, w = fun ht =>
      dirDeriv (fun A => (W ht.1).a ht.2.2 (translate ht.2.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))))
        B es Xs := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : F.SbarIdx (m + 1) → ℝ, S = fun i =>
      dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs := ⟨_, rfl⟩
  have e1 : ∀ t, d (Sum.inl t) = S (Sum.inl t) := fun t => by
    rw [hd, hSd]
    exact congrArg (fun f => dirDeriv f B es Xs) (remTerm_succ_inl F hm1 W h₀ h₁ t)
  have e2 : ∀ x, d (Sum.inr (Sum.inl x)) = S (Sum.inr x) := fun x => by
    rw [hd, hSd]
    exact congrArg (fun f => dirDeriv f B es Xs) (remTerm_succ_inr_inl F hm1 W h₀ h₁ x)
  have hW' : ∀ h : Fin (q + 1), Summable fun t => w (h, t) := by
    rw [hw]
    exact hW
  have hS' : Summable S := by
    rw [hSd]
    exact hS
  obtain ⟨g, hg⟩ : ∃ g : Fin (q + 1) × (Pt ℤ × Finset (Link ℤ)) → ℝ,
      g = fun ht => -F.βs (m + 1) ^ ((1 : ℝ) - ht.1) * w ht := ⟨_, rfl⟩
  have e3 : ∀ ht, d (Sum.inr (Sum.inr ht)) = g ht := fun ht => by
    rw [hd, hg, hw]
    dsimp only
    rw [remTerm_succ_inr_inr F hm1 W h₀ h₁ ht, dirDeriv_const_mul]
  have hG : HasSum g (∑ a, ∑' b, g (a, b)) := hasSum_fintype_prod g fun h => by
    rw [hg]
    beta_reduce
    exact (hW' h).mul_left (-F.βs (m + 1) ^ ((1 : ℝ) - ((h : ℕ) : ℝ)))
  have hS1 : Summable fun t => S (Sum.inl t) := hS'.comp_injective Sum.inl_injective
  have hS2 : Summable fun x => S (Sum.inr x) := hS'.comp_injective Sum.inr_injective
  have hd1 : Summable fun t => d (Sum.inl t) := by
    rw [funext e1]
    exact hS1
  have hd2 : Summable fun x => d (Sum.inr (Sum.inl x)) := by
    rw [funext e2]
    exact hS2
  have hd3 : Summable fun ht => d (Sum.inr (Sum.inr ht)) := by
    rw [funext e3]
    exact hG.summable
  have hd23 : Summable fun y => d (Sum.inr y) := Summable.sum (fun y => d (Sum.inr y)) hd2 hd3
  have hL : (∑' i, dirDeriv (fun A => F.remTerm (m + 1) hm1 q W i
      ((F.βs (m + 1) / F.βs m) ^ ((1 : ℝ) / 2) • A)) B es Xs) = ∑' i, d i := by rw [hd]
  have hR1 : (∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B es Xs) =
      ∑' i, S i := by rw [hSd]
  have hR2 : ∀ h : Fin (q + 1), (∑' t : Pt ℤ × Finset (Link ℤ),
      dirDeriv (fun A => (W h).a t.2 (translate t.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)))) B es Xs) =
      ∑' t, w (h, t) := fun h => by rw [hw]
  rw [hL, hR1, Finset.sum_congr rfl fun h _ => by rw [hR2 h]]
  rw [Summable.tsum_sum (f := d) hd1 hd23, Summable.tsum_sum (f := fun y => d (Sum.inr y)) hd2 hd3,
    Summable.tsum_sum (f := S) hS1 hS2]
  rw [tsum_congr e1, tsum_congr e2, tsum_congr e3, hG.tsum_eq, hg]
  simp only [tsum_mul_left, neg_mul, tsum_neg, Finset.sum_neg_distrib]
  ring

end Terms

end YMFlow.M2.Proofs.OneStep
