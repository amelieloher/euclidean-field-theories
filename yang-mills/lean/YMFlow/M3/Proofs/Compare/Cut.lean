module

public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.Lib.Resolvent.PK2
public import YMFlow.Lib.Resolvent.RS2
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.compare: the cut variation `χ_Rℳ₁` (B:730-732, Step 3)

`χ_Rℳ` multiplies each entry of `ℳ` at the displacement `x` by `χ_R(x)` (`TKer.cutoff`). It has the symmetries of a
pair if `ℳ` has them (`χ_R` depends only on the displacement and is even), and it decays faster than every power if
the coefficients of `ℳ` in transport frames are bounded on the ball `|x| ≤ 2R` (which holds for the class `O_a`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow

variable {N : ℕ} {S S' : Type}

theorem cutoff_frame_coeff (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (ψ : (Dir → ℝ) → ℝ)
    (F : TKer N S S') (j : ℕ) (s : S) (s' : S') (α β : LieIdx N) :
    taylorCoeff j (fun t => (F.cutoff dS dS' ψ).frame X dS dS' t s s' α β) =
      ψ (dS.pos s - dS'.pos s') * taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) := by
  simp only [Lib.Resolvent.cutoff_frame, Matrix.smul_apply, smul_eq_mul]
  exact YMFlow.Lib.Taylor.taylorCoeff_const_mul _ _ j

/-- **The cut kernel has the symmetries of a pair**, for a weight `ψ` of the displacement which is invariant under
the translations and the inversion of the sites and bounded by one. -/
theorem pairSymm_cutoff {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {ψ : (Dir → ℝ) → ℝ} {F : TKer N S S'}
    (hsh : ∀ u s s', ψ (dS.pos (dS.shift u s) - dS'.pos (dS'.shift u s')) = ψ (dS.pos s - dS'.pos s'))
    (hinv : ∀ s s', ψ (dS.pos (dS.inv s) - dS'.pos (dS'.inv s')) = ψ (dS.pos s - dS'.pos s'))
    (hle : ∀ x, |ψ x| ≤ 1) (hF : F.PairSymm X dS dS') : (F.cutoff dS dS' ψ).PairSymm X dS dS' := by
  obtain ⟨hm, hc, hi, ⟨C, hp⟩⟩ := hF
  refine ⟨fun u hu n s s' α β => ?_, fun n s s' => ?_, fun n s s' => ?_, ⟨C, fun n s s' α β => ?_⟩⟩
  · have e : (fun t => (magPhase X t ((u 0 : ℝ) * dS.pos s 1) *
        (F.cutoff dS dS' ψ).eval t (dS.shift u s) (dS'.shift u s') *
        magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β) = fun t => ψ (dS.pos s - dS'.pos s') *
        (magPhase X t ((u 0 : ℝ) * dS.pos s 1) * F.eval t (dS.shift u s) (dS'.shift u s') *
          magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β := by
      funext t
      rw [YMFlow.Lib.Resolvent.eval_cutoff, hsh, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [e, YMFlow.Lib.Taylor.taylorCoeff_const_mul, hm u hu n s s' α β]
    rfl
  · simp only [TKer.cutoff, Matrix.mul_smul, Matrix.smul_mul, hc n s s']
  · simp only [TKer.cutoff, hinv, smul_comm _ (ψ _)]
    rw [hi n s s']
  · simp only [TKer.cutoff, Matrix.smul_apply, smul_eq_mul, abs_mul]
    calc |ψ (dS.pos s - dS'.pos s')| * |F n s s' α β| ≤ 1 * |F n s s' α β| :=
          mul_le_mul_of_nonneg_right (hle _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hp n s s' α β

/-- **The cut kernel decays faster than every power**, if the coefficients of `F` in transport frames are bounded on
the ball of radius `2R` and the weight vanishes outside it. -/
theorem rapidDecay_cutoff {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {ψ : (Dir → ℝ) → ℝ} {F : TKer N S S'}
    {R B : ℝ} (hR : 0 ≤ R) (hle : ∀ x, |ψ x| ≤ 1) (hz : ∀ x, 2 * R < enorm4 x → ψ x = 0)
    (hB : ∀ (j : Fin 3) s s' α β, enorm4 (dS.pos s - dS'.pos s') ≤ 2 * R →
      |taylorCoeff j (fun t => F.frame X dS dS' t s s' α β)| ≤ B) :
    (F.cutoff dS dS' ψ).RapidDecay X dS dS' := by
  intro k
  refine ⟨max B 0 * (1 + 2 * R) ^ (k : ℝ), fun j s s' α β => ?_⟩
  rw [cutoff_frame_coeff]
  set x := dS.pos s - dS'.pos s'
  have hx0 : 0 ≤ enorm4 x := Real.sqrt_nonneg _
  by_cases hx : 2 * R < enorm4 x
  · rw [hz x hx, zero_mul, abs_zero]
    positivity
  · rw [not_lt] at hx
    have h1 : |ψ x * taylorCoeff j (fun t => F.frame X dS dS' t s s' α β)| ≤ max B 0 := by
      rw [abs_mul]
      calc |ψ x| * |taylorCoeff j (fun t => F.frame X dS dS' t s s' α β)| ≤ 1 * max B 0 :=
            mul_le_mul (hle x) ((hB j s s' α β hx).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
        _ = max B 0 := one_mul _
    have h2 : 1 ≤ (1 + 2 * R) ^ (k : ℝ) * (1 + enorm4 x) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg k)
    calc |ψ x * taylorCoeff j (fun t => F.frame X dS dS' t s s' α β)| ≤ max B 0 * 1 :=
          by rw [mul_one]; exact h1
      _ ≤ max B 0 * ((1 + 2 * R) ^ (k : ℝ) * (1 + enorm4 x) ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = _ := by ring

/-- The coefficients of a family of the class `O_a` in transport frames are bounded on every ball. -/
theorem isClassO_ball {T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T}
    {typ' : S' → T'} {a : ℤ} {F : ℝ → TKer N S S'} (h : IsClassO X dS dS' typ typ' a F) {R : ℝ} (hR : 2 ≤ R)
    (ρ : ℝ) : ∃ B : ℝ, ∀ (j : Fin 3) s s' α β, enorm4 (dS.pos s - dS'.pos s') ≤ ρ →
      |taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β)| ≤ B := by
  obtain ⟨C, Cq, Fn, hC, hCq, hd⟩ := YMFlow.Lib.Resolvent.isClassO_data h
  have hL : 0 < Real.log R := Real.log_pos (by linarith)
  let E : ℝ := |(a : ℝ) - 4| + 4
  refine ⟨max (C * (1 + Real.log R) ^ C)
    (Cq 0 * (max ρ 1) ^ E * (Real.log R + Real.log (2 + max ρ 1)) ^ C), fun j s s' α β hρ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hd R hR j
  set x := dS.pos s - dS'.pos s'
  by_cases hx : enorm4 x ≤ 1
  · exact (h1 s s' α β hx).trans (le_max_left _ _)
  · rw [not_le] at hx
    refine le_trans ?_ (le_max_right _ _)
    rw [h2 s s' α β hx.le]
    have hb := (h3 (typ s) (typ' s') α β).2 0 x hx.le
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
    refine hb.trans ?_
    have hm : enorm4 x ≤ max ρ 1 := hρ.trans (le_max_left _ _)
    have hE : enorm4 x ^ ((a : ℝ) - 4 + 2 * ((j : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ≤ (max ρ 1) ^ E := by
      have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      calc enorm4 x ^ ((a : ℝ) - 4 + 2 * ((j : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ≤ enorm4 x ^ E :=
            Real.rpow_le_rpow_of_exponent_le hx.le (by
              simp only [Nat.cast_zero, sub_zero, E]
              linarith [le_abs_self ((a : ℝ) - 4)])
        _ ≤ (max ρ 1) ^ E := Real.rpow_le_rpow (by linarith) hm (by positivity)
    have hlog : Real.log R + Real.log (2 + enorm4 x) ≤ Real.log R + Real.log (2 + max ρ 1) := by
      gcongr
    have hl0 : 0 ≤ Real.log R + Real.log (2 + enorm4 x) :=
      add_nonneg hL.le (Real.log_nonneg (by linarith))
    calc Cq 0 * enorm4 x ^ ((a : ℝ) - 4 + 2 * ((j : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) *
          (Real.log R + Real.log (2 + enorm4 x)) ^ C
        ≤ Cq 0 * (max ρ 1) ^ E * (Real.log R + Real.log (2 + max ρ 1)) ^ C := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hE (hCq 0)) (Real.rpow_le_rpow hl0 hlog (by linarith))
            (Real.rpow_nonneg hl0 _) (mul_nonneg (hCq 0) (Real.rpow_nonneg (by positivity) _))

end YMFlow.M3.Proofs.Compare
