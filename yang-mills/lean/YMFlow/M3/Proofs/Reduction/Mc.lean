module

public import YMFlow.M3.Proofs.Reduction.Pair
public import YMFlow.Lib.Misc.XT1
public import YMFlow.Lib.Resolvent.RS2

/-!
# l.reduction, helper: the cutoff generator `χ_Rℳ̇`

A cutoff `ψ(pos s - pos s')F` keeps the symmetries of a pair when `ψ` is even and bounded by one
(`pairSymm_cutoff`); `χ_Rℳ̇` decays faster than every power since it has compact support and `Ṁ` is a polynomial
(`rapid_Mc`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

section Cut

variable {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {ψ : (Dir → ℝ) → ℝ} {F : TKer N S S'}

theorem cutoff_apply (n : Fin 3) (s : S) (s' : S') (α β : LieIdx N) :
    F.cutoff dS dS' ψ n s s' α β = ψ (dS.pos s - dS'.pos s') * F n s s' α β := rfl

theorem commMagnetic_cutoff {X : Lie N} (hp : Lib.Torus.ShiftPos dS) (hp' : Lib.Torus.ShiftPos dS') (h : F.CommMagnetic X dS dS') :
    (F.cutoff dS dS' ψ).CommMagnetic X dS dS' := by
  intro u _ n s s' α β
  have h1 := h u trivial n s s' α β
  have e : dS.pos (dS.shift u s) - dS'.pos (dS'.shift u s') = dS.pos s - dS'.pos s' := by
    rw [hp, hp', add_sub_add_right_eq_sub]
  simp only [Lib.Resolvent.eval_cutoff, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rw [Lib.Taylor.taylorCoeff_const_mul, h1]
  rfl

theorem commColourX_cutoff {X : Lie N} (h : F.CommColourX X) : (F.cutoff dS dS' ψ).CommColourX X := by
  intro n s s'
  show adMat X * (ψ _ • F n s s') = (ψ _ • F n s s') * adMat X
  rw [Matrix.mul_smul, Matrix.smul_mul, h]

theorem commInversion_cutoff (hi : ∀ s, dS.pos (dS.inv s) = -dS.pos s) (hi' : ∀ s, dS'.pos (dS'.inv s) = -dS'.pos s)
    (hψ : ∀ y, ψ (-y) = ψ y) (h : F.CommInversion dS dS') : (F.cutoff dS dS' ψ).CommInversion dS dS' := by
  intro n s s'
  show (dS.invSign s * dS'.invSign s') • (ψ (dS.pos (dS.inv s) - dS'.pos (dS'.inv s')) • F n (dS.inv s) (dS'.inv s')) =
    ψ (dS.pos s - dS'.pos s') • F n s s'
  rw [hi, hi', show -dS.pos s - -dS'.pos s' = -(dS.pos s - dS'.pos s') by abel, hψ, smul_comm, h]

theorem polyGrowth_cutoff (hψ : ∀ y, |ψ y| ≤ 1) (h : F.PolyGrowth dS dS') : (F.cutoff dS dS' ψ).PolyGrowth dS dS' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n s s' α β => ?_⟩
  rw [cutoff_apply, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hψ _)).trans (hC n s s' α β)

end Cut

/-- **`χ_Rℳ̇` has the symmetries of a pair.** -/
theorem pairSymm_Mc {X : Lie N} {χ : ℝ → ℝ} (hχ : IsCutoff χ) (R : ℝ) (h : (MdotKer X).PairSymm X ptSites linkSites) :
    ((MdotKer X).cutoff ptSites linkSites (chiR χ R)).PairSymm X ptSites linkSites :=
  ⟨commMagnetic_cutoff Lib.Torus.shiftPos_pt Lib.Torus.shiftPos_link h.1, commColourX_cutoff h.2.1,
    commInversion_cutoff Lib.Misc.pos_inv_pt Lib.Misc.pos_inv_link (chiR_neg χ R) h.2.2.1, polyGrowth_cutoff (Lib.Misc.chiR_abs hχ R) h.2.2.2⟩

theorem mdot_entry (X : Lie N) (t : ℝ) (i : Dir) (x : Dir → ℝ) (γ β : LieIdx N) :
    Mdot X t i x γ β = t ^ 1 * ((1 / (4 * Real.pi ^ 2)) * (perpV x i / 2) * adMat X γ β) +
      t ^ 2 * (-(1 / (4 * Real.pi ^ 2)) * ((esq x / 48 - 1 / 192) * x i) * (adMat X * adMat X) γ β) := by
  simp only [Mdot, zfrak, smul_mul_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem smM_mdot (X : Lie N) (i : Dir) (x : Dir → ℝ) : Lib.Taylor.SmM (fun t => Mdot X t i x) := fun γ β => by
  simp only [mdot_entry]
  fun_prop

/-- The coefficients of `Ṁ` grow like `|x|³`. -/
theorem mdot_coef_le (X : Lie N) (j : Fin 3) (i : Dir) (x : Dir → ℝ) (γ β : LieIdx N) :
    |taylorCoeff j (fun t => Mdot X t i x γ β)| ≤
      (|adMat X γ β| + |(adMat X * adMat X) γ β|) * (1 + enorm4 x) ^ 3 := by
  set a := (1 / (4 * Real.pi ^ 2)) * (perpV x i / 2) * adMat X γ β
  set b := -(1 / (4 * Real.pi ^ 2)) * ((esq x / 48 - 1 / 192) * x i) * (adMat X * adMat X) γ β
  have e : (fun t => Mdot X t i x γ β) = fun t => t ^ 1 * a + t ^ 2 * b := funext fun t => mdot_entry X t i x γ β
  have hj : (j : ℕ) ≤ 2 := by omega
  rw [e, Lib.Taylor.taylorCoeff_add (by fun_prop) (by fun_prop) hj, Lib.Taylor.taylorCoeff_pow_mul, Lib.Taylor.taylorCoeff_pow_mul]
  have hp : 0 < 4 * Real.pi ^ 2 := by positivity
  have hc : 1 / (4 * Real.pi ^ 2) ≤ 1 := by
    rw [div_le_one hp]; nlinarith [Real.two_le_pi]
  have hc0 : 0 ≤ 1 / (4 * Real.pi ^ 2) := by positivity
  have n0 := Lib.Misc.enorm4_nonneg x
  have hxi := Lib.Misc.abs_le_enorm4 x i
  have hpv := Lib.Misc.gs_perp_le x i
  have hes : esq x = enorm4 x ^ 2 := Lib.Misc.esq_eq_sq x
  have ha : |a| ≤ |adMat X γ β| * (1 + enorm4 x) ^ 3 := by
    simp only [a, abs_mul, abs_div, abs_of_nonneg hc0]
    have : |perpV x i| / |(2 : ℝ)| ≤ (1 + enorm4 x) ^ 3 := by
      rw [abs_two]; nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ 1 + enorm4 x) 3]
    calc 1 / (4 * Real.pi ^ 2) * (|perpV x i| / |(2 : ℝ)|) * |adMat X γ β|
        ≤ 1 * (1 + enorm4 x) ^ 3 * |adMat X γ β| := by gcongr
      _ = _ := by ring
  have hb : |b| ≤ |(adMat X * adMat X) γ β| * (1 + enorm4 x) ^ 3 := by
    simp only [b, abs_mul, abs_neg, abs_of_nonneg hc0]
    have h1 : |esq x / 48 - 1 / 192| ≤ (1 + enorm4 x) ^ 2 := by
      rw [abs_le, hes]; constructor <;> nlinarith
    have h2 : |esq x / 48 - 1 / 192| * |x i| ≤ (1 + enorm4 x) ^ 3 := by
      have := mul_le_mul h1 (hxi.trans (by linarith : enorm4 x ≤ 1 + enorm4 x)) (abs_nonneg _) (by positivity)
      linarith [pow_succ (1 + enorm4 x) 2]
    calc 1 / (4 * Real.pi ^ 2) * (|esq x / 48 - 1 / 192| * |x i|) * |(adMat X * adMat X) γ β|
        ≤ 1 * (1 + enorm4 x) ^ 3 * |(adMat X * adMat X) γ β| := by gcongr
      _ = _ := by ring
  have hj' : ((j : ℕ) = 1 ∧ (j : ℕ) ≠ 2) ∨ ((j : ℕ) = 2 ∧ (j : ℕ) ≠ 1) ∨ ((j : ℕ) ≠ 1 ∧ (j : ℕ) ≠ 2) := by omega
  have hab : |a| + |b| ≤ (|adMat X γ β| + |(adMat X * adMat X) γ β|) * (1 + enorm4 x) ^ 3 := by
    rw [add_mul]; exact add_le_add ha hb
  rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, if_neg h2, add_zero]; linarith [abs_nonneg b]
  · rw [if_neg h2, if_pos h1, zero_add]; linarith [abs_nonneg a]
  · rw [if_neg h1, if_neg h2, add_zero, abs_zero]; positivity

/-- **`χ_Rℳ̇` decays faster than every power.** -/
theorem rapid_Mc {X : Lie N} {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) :
    ((MdotKer X).cutoff ptSites linkSites (chiR χ R)).RapidDecay X ptSites linkSites := by
  intro k
  set MA := ∑ γ : LieIdx N, ∑ β : LieIdx N, (|adMat X γ β| + |(adMat X * adMat X) γ β|)
  have hMA : ∀ γ β, |adMat X γ β| + |(adMat X * adMat X) γ β| ≤ MA := fun γ β => by
    have h1 : |adMat X γ β| + |(adMat X * adMat X) γ β| ≤ ∑ β' : LieIdx N, (|adMat X γ β'| + |(adMat X * adMat X) γ β'|) :=
      Finset.single_le_sum (f := fun β' => |adMat X γ β'| + |(adMat X * adMat X) γ β'|) (fun _ _ => by positivity)
        (Finset.mem_univ β)
    exact h1.trans (Finset.single_le_sum (f := fun γ' => ∑ β' : LieIdx N, (|adMat X γ' β'| + |(adMat X * adMat X) γ' β'|))
      (fun _ _ => by positivity) (Finset.mem_univ γ))
  have hMA0 : 0 ≤ MA := by positivity
  refine ⟨MA * (1 + 2 * R) ^ (3 + k), fun j x e α β => ?_⟩
  set Δ := ptSites.pos x - linkSites.pos e
  have hM : MdotKer X = TKer.ofFrame X ptSites linkSites (fun t x e => Mdot X t e.2 (ptR x - midpt e)) := rfl
  have e1 : (fun t => ((MdotKer X).cutoff ptSites linkSites (chiR χ R)).frame X ptSites linkSites t x e α β) =
      fun t => chiR χ R Δ * (MdotKer X).frame X ptSites linkSites t x e α β := funext fun t => by
    simp only [TKer.frame, Lib.Resolvent.eval_cutoff, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Δ]
  have e2 : taylorCoeff j (fun t => (MdotKer X).frame X ptSites linkSites t x e α β) =
      taylorCoeff j (fun t => Mdot X t e.2 Δ α β) := by
    have := congrFun (congrFun (Lib.Taylor.tcM_frame_ofFrame X ptSites linkSites
      (fun t x e => Mdot X t e.2 (ptR x - midpt e)) x e (smM_mdot X e.2 _) j) α) β
    rw [← hM] at this
    exact this
  rw [e1, Lib.Taylor.taylorCoeff_const_mul, e2, abs_mul]
  have hd0 := Lib.Misc.enorm4_nonneg Δ
  have hpos : 0 < 1 + enorm4 Δ := by linarith
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  by_cases hΔ : 2 * R ≤ enorm4 Δ
  · rw [Lib.Misc.chiR_zero hχ hR hΔ, abs_zero, zero_mul]; positivity
  · push Not at hΔ
    have hc := (mdot_coef_le X j e.2 Δ α β).trans (mul_le_mul_of_nonneg_right (hMA α β) (by positivity))
    have hb : (1 + enorm4 Δ) ^ 3 ≤ (1 + 2 * R) ^ 3 := pow_le_pow_left₀ hpos.le (by linarith) 3
    have hk : (1 + enorm4 Δ) ^ k ≤ (1 + 2 * R) ^ k := pow_le_pow_left₀ hpos.le (by linarith) k
    have hk0 : 0 < (1 + enorm4 Δ) ^ k := pow_pos hpos k
    rw [← div_eq_mul_inv, le_div_iff₀ hk0, pow_add]
    calc |chiR χ R Δ| * |taylorCoeff j fun t => Mdot X t e.2 Δ α β| * (1 + enorm4 Δ) ^ k
        ≤ 1 * (MA * (1 + enorm4 Δ) ^ 3) * (1 + enorm4 Δ) ^ k := by
          gcongr
          · exact Lib.Misc.chiR_abs hχ R Δ
      _ ≤ MA * ((1 + 2 * R) ^ 3 * (1 + 2 * R) ^ k) := by
          rw [one_mul, mul_assoc]; gcongr

end YMFlow.M3.Proofs.Reduction
