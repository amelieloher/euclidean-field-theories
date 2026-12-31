module

public import YMFlow.M3.Proofs.Compare.Size

/-!
# l.compare: sums and multiples of families of a size

`TKer.HasSize` is preserved by sums (`hs_add`), by multiples with coefficients at most one (`hs_smul`), and a family of
the size `S` has every size `S'` with `S ≤ cS'` (`hs_mono`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open scoped ContDiff

variable {N : ℕ} {S S' T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T} {typ' : S' → T'}

theorem sz_tc_smul (c : ℝ) (F : TKer N S S') (j : ℕ) (s : S) (s' : S') (α β : LieIdx N) :
    taylorCoeff j (fun t => (c • F).frame X dS dS' t s s' α β) = c * taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) := by
  have e : (fun t => (c • F).frame X dS dS' t s s' α β) = fun t => c * F.frame X dS dS' t s s' α β := funext fun t => by
    have : (c • F).eval t s s' = c • F.eval t s s' := by
      simp only [TKer.eval, Finset.smul_sum, Pi.smul_apply]
      exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _
    simp only [TKer.frame, this, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [e]; exact YMFlow.Lib.Taylor.taylorCoeff_const_mul c _ j

theorem sz_log_mono {R C C' : ℝ} (hR : 2 ≤ R) (h : C ≤ C') : (1 + Real.log R) ^ C ≤ (1 + Real.log R) ^ C' :=
  Real.rpow_le_rpow_of_exponent_le (Lib.Taylor.one_le_one_add_log hR) h

/-- **Sums of functions of a size.** -/
theorem hsf_add {F G : ℝ → Fin 3 → (Dir → ℝ) → ℝ} {Sz : ℝ → ℝ} (hF : HasSizeFun F Sz) (hG : HasSizeFun G Sz) :
    HasSizeFun (fun R j => F R j + G R j) Sz := by
  obtain ⟨hS, C₁, Cq₁, h₁⟩ := hF
  obtain ⟨-, C₂, Cq₂, h₂⟩ := hG
  refine ⟨hS, max C₁ C₂, fun q => max (Cq₁ q) 0 + max (Cq₂ q) 0, fun R hR j x hx1 hx2 => ?_⟩
  obtain ⟨c₁, b₁⟩ := h₁ R hR j x hx1 hx2
  obtain ⟨c₂, b₂⟩ := h₂ R hR j x hx1 hx2
  refine ⟨c₁.add c₂, fun q => ?_⟩
  rw [iteratedFDeriv_add_apply (c₁.of_le (by exact_mod_cast le_top)) (c₂.of_le (by exact_mod_cast le_top))]
  have hR0 : 0 < R := by linarith
  have hP : 0 ≤ Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) := by have := hS R hR; positivity
  have k₁ : ‖iteratedFDeriv ℝ q (F R j) x‖ ≤ max (Cq₁ q) 0 * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ))) *
      (1 + Real.log R) ^ max C₁ C₂ := by
    refine (b₁ q).trans ?_
    calc Cq₁ q * Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₁
        = Cq₁ q * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ))) * (1 + Real.log R) ^ C₁ := by ring
      _ ≤ max (Cq₁ q) 0 * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ))) * (1 + Real.log R) ^ max C₁ C₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) (sz_log_mono hR (le_max_left _ _))
            (Real.rpow_nonneg (by linarith [Lib.Taylor.one_le_one_add_log hR]) _) (by positivity)
  have k₂ : ‖iteratedFDeriv ℝ q (G R j) x‖ ≤ max (Cq₂ q) 0 * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ))) *
      (1 + Real.log R) ^ max C₁ C₂ := by
    refine (b₂ q).trans ?_
    calc Cq₂ q * Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₂
        = Cq₂ q * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ))) * (1 + Real.log R) ^ C₂ := by ring
      _ ≤ max (Cq₂ q) 0 * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ))) * (1 + Real.log R) ^ max C₁ C₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) (sz_log_mono hR (le_max_right _ _))
            (Real.rpow_nonneg (by linarith [Lib.Taylor.one_le_one_add_log hR]) _) (by positivity)
  calc ‖iteratedFDeriv ℝ q (F R j) x + iteratedFDeriv ℝ q (G R j) x‖
      ≤ ‖iteratedFDeriv ℝ q (F R j) x‖ + ‖iteratedFDeriv ℝ q (G R j) x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add k₁ k₂
    _ = _ := by ring

/-- **Multiples of functions of a size** with coefficients at most one. -/
theorem hsf_smul {F : ℝ → Fin 3 → (Dir → ℝ) → ℝ} {Sz : ℝ → ℝ} (hF : HasSizeFun F Sz) (c : ℝ → ℝ)
    (hc : ∀ R, 2 ≤ R → |c R| ≤ 1) : HasSizeFun (fun R j x => c R * F R j x) Sz := by
  obtain ⟨hS, C₁, Cq₁, h₁⟩ := hF
  refine ⟨hS, C₁, fun q => max (Cq₁ q) 0, fun R hR j x hx1 hx2 => ?_⟩
  obtain ⟨c₁, b₁⟩ := h₁ R hR j x hx1 hx2
  refine ⟨contDiffAt_const.mul c₁, fun q => ?_⟩
  have e : (fun x => c R * F R j x) = c R • F R j := rfl
  show ‖iteratedFDeriv ℝ q (fun x => c R * F R j x) x‖ ≤ _
  rw [e, iteratedFDeriv_const_smul_apply (c₁.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs]
  have hR0 : 0 < R := by linarith
  have hP : 0 ≤ Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₁ := by
    have := hS R hR; have := Lib.Taylor.one_le_one_add_log hR; positivity
  calc |c R| * ‖iteratedFDeriv ℝ q (F R j) x‖ ≤ 1 * (Cq₁ q * Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) *
        (1 + Real.log R) ^ C₁) := mul_le_mul (hc R hR) (b₁ q) (norm_nonneg _) zero_le_one
    _ = Cq₁ q * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₁) := by ring
    _ ≤ max (Cq₁ q) 0 * (Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₁) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hP
    _ = _ := by ring

/-- **A function of the size `S` has the size `S'`** if `S ≤ cS'`. -/
theorem hsf_mono {F : ℝ → Fin 3 → (Dir → ℝ) → ℝ} {Sz Sz' : ℝ → ℝ} (hF : HasSizeFun F Sz) (hS' : ∀ R, 2 ≤ R → 0 ≤ Sz' R)
    {c : ℝ} (h : ∀ R, 2 ≤ R → Sz R ≤ c * Sz' R) : HasSizeFun F Sz' := by
  obtain ⟨hS, C₁, Cq₁, h₁⟩ := hF
  refine ⟨hS', C₁, fun q => max (Cq₁ q) 0 * c, fun R hR j x hx1 hx2 => ?_⟩
  obtain ⟨c₁, b₁⟩ := h₁ R hR j x hx1 hx2
  refine ⟨c₁, fun q => (b₁ q).trans ?_⟩
  have hR0 : 0 < R := by linarith
  have hP : 0 ≤ R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₁ := by
    have := Lib.Taylor.one_le_one_add_log hR; positivity
  have := hS R hR
  calc Cq₁ q * Sz R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₁
      = Cq₁ q * Sz R * (R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₁) := by ring
    _ ≤ max (Cq₁ q) 0 * (c * Sz' R) * (R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C₁) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (h R hR) (hS R hR) (le_max_right _ _)) hP
    _ = _ := by ring

section Ker

variable {L L' : ℝ → TKer N S S'} {Sz : ℝ → ℝ}

theorem hs_glob_le {C Sz₀ Y : ℝ} (hY : 1 ≤ Y) (hS : 0 ≤ Sz₀) {v : ℝ} (hv : |v| ≤ C * Sz₀ * Y ^ C) :
    |v| ≤ (|C| + 1) * Sz₀ * Y ^ (|C| + 1) := by
  have h1 : C * Sz₀ * Y ^ C ≤ |C| * Sz₀ * Y ^ |C| :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hS) (Real.rpow_le_rpow_of_exponent_le hY (le_abs_self C))
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (abs_nonneg _) hS)
  have h2 : |C| ≤ |C| + 1 := by linarith
  have h3 : |C| * Sz₀ * Y ^ |C| ≤ (|C| + 1) * Sz₀ * Y ^ (|C| + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h2 hS) (Real.rpow_le_rpow_of_exponent_le hY h2)
      (Real.rpow_nonneg (by linarith) _) (by positivity)
  linarith

/-- **Sums of families of a size.** -/
theorem hs_add (h : TKer.HasSize X dS dS' typ typ' L Sz) (h' : TKer.HasSize X dS dS' typ typ' L' Sz) :
    TKer.HasSize X dS dS' typ typ' (fun R => L R + L' R) Sz := by
  obtain ⟨hS, ⟨Fn, hFn, hsf⟩, C, hC⟩ := h
  obtain ⟨-, ⟨Fn', hFn', hsf'⟩, C', hC'⟩ := h'
  refine ⟨hS, ⟨fun τ τ' α β R j x => Fn τ τ' α β R j x + Fn' τ τ' α β R j x, fun R hR j s s' α β h1 h2 => ?_,
    fun τ τ' α β => hsf_add (hsf τ τ' α β) (hsf' τ τ' α β)⟩, 2 * max (max C C') 1, fun R hR j s s' α β => ?_⟩
  · rw [YMFlow.Lib.Resolvent.taylorCoeff_frame_add, hFn R hR j s s' α β h1 h2, hFn' R hR j s s' α β h1 h2]
  · rw [YMFlow.Lib.Resolvent.taylorCoeff_frame_add]
    set Y := R + enorm4 (dS.pos s - dS'.pos s')
    have hY : 1 ≤ Y := by linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s - dS'.pos s')]
    set M := max (max C C') 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hS0 := hS R hR
    have k : ∀ D : ℝ, D ≤ M → D * Sz R * Y ^ D ≤ M * Sz R * Y ^ (2 * M) := fun D hD =>
      calc D * Sz R * Y ^ D ≤ M * Sz R * Y ^ M := mul_le_mul (mul_le_mul_of_nonneg_right hD hS0)
            (Real.rpow_le_rpow_of_exponent_le hY hD) (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ ≤ M * Sz R * Y ^ (2 * M) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
            (by positivity)
    have a1 := (hC R hR j s s' α β).trans (k C ((le_max_left _ _).trans (le_max_left _ _)))
    have a2 := (hC' R hR j s s' α β).trans (k C' ((le_max_right _ _).trans (le_max_left _ _)))
    calc _ ≤ |taylorCoeff j (fun t => (L R).frame X dS dS' t s s' α β)| +
          |taylorCoeff j (fun t => (L' R).frame X dS dS' t s s' α β)| := abs_add_le _ _
      _ ≤ M * Sz R * Y ^ (2 * M) + M * Sz R * Y ^ (2 * M) := add_le_add a1 a2
      _ = _ := by ring

/-- **Multiples of families of a size** with coefficients at most one. -/
theorem hs_smul (h : TKer.HasSize X dS dS' typ typ' L Sz) (c : ℝ → ℝ) (hc : ∀ R, 2 ≤ R → |c R| ≤ 1) :
    TKer.HasSize X dS dS' typ typ' (fun R => c R • L R) Sz := by
  obtain ⟨hS, ⟨Fn, hFn, hsf⟩, C, hC⟩ := h
  refine ⟨hS, ⟨fun τ τ' α β R j x => c R * Fn τ τ' α β R j x, fun R hR j s s' α β h1 h2 => ?_,
    fun τ τ' α β => hsf_smul (hsf τ τ' α β) c hc⟩, |C| + 1, fun R hR j s s' α β => ?_⟩
  · rw [sz_tc_smul, hFn R hR j s s' α β h1 h2]
  · rw [sz_tc_smul]
    have hY : 1 ≤ R + enorm4 (dS.pos s - dS'.pos s') := by
      linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s - dS'.pos s')]
    refine hs_glob_le hY (hS R hR) ?_
    rw [abs_mul]
    calc |c R| * |taylorCoeff j (fun t => (L R).frame X dS dS' t s s' α β)|
        ≤ 1 * |taylorCoeff j (fun t => (L R).frame X dS dS' t s s' α β)| :=
          mul_le_mul_of_nonneg_right (hc R hR) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hC R hR j s s' α β

/-- **A family of the size `S` has the size `S'`** if `S ≤ cS'`. -/
theorem hs_mono (h : TKer.HasSize X dS dS' typ typ' L Sz) {Sz' : ℝ → ℝ} (hS' : ∀ R, 2 ≤ R → 0 ≤ Sz' R) {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ R, 2 ≤ R → Sz R ≤ c * Sz' R) : TKer.HasSize X dS dS' typ typ' L Sz' := by
  obtain ⟨hS, ⟨Fn, hFn, hsf⟩, C, hC⟩ := h
  refine ⟨hS', ⟨Fn, hFn, fun τ τ' α β => hsf_mono (hsf τ τ' α β) hS' hle⟩, |C| * c + |C| + 1,
    fun R hR j s s' α β => ?_⟩
  have hY : 1 ≤ R + enorm4 (dS.pos s - dS'.pos s') := by
    linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s - dS'.pos s')]
  have hS0 := hS R hR
  have hS'0 := hS' R hR
  have e := hC R hR j s s' α β
  set Y := R + enorm4 (dS.pos s - dS'.pos s')
  have hY0 : 0 ≤ Y := by linarith
  have hca : 0 ≤ |C| * c := mul_nonneg (abs_nonneg _) hc
  calc _ ≤ C * Sz R * Y ^ C := e
    _ ≤ |C| * Sz R * Y ^ |C| := mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hS0)
          (Real.rpow_le_rpow_of_exponent_le hY (le_abs_self C)) (Real.rpow_nonneg hY0 _) (mul_nonneg (abs_nonneg _) hS0)
    _ ≤ |C| * (c * Sz' R) * Y ^ |C| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle R hR) (abs_nonneg _))
          (Real.rpow_nonneg hY0 _)
    _ = (|C| * c) * Sz' R * Y ^ |C| := by ring
    _ ≤ (|C| * c + |C| + 1) * Sz' R * Y ^ (|C| * c + |C| + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hS'0)
          (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) (Real.rpow_nonneg hY0 _) (by positivity)

end Ker

end YMFlow.M3.Proofs.Compare
