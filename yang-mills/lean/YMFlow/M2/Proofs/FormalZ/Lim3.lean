module

public import YMFlow.M2.Proofs.FormalZ.YMaj2
import YMFlow.Lib.Misc.Misc05

/-!
# x.formalz, helper: `Γ_m → Γ_∞`, `J_m → J_∞` (l.fluctuation (v), l.km) and `Y_{m} → Y_∞` (the limits of the flow)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Function Filter

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

theorem tendsto_of_abs_le {u : ℕ → ℝ} {L : ℝ} {w : ℕ → ℝ} (h : ∀ m, |u m - L| ≤ w m)
    (hw : Tendsto w atTop (𝓝 0)) : Tendsto u atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => by rw [Real.norm_eq_abs]; exact h m) hw

theorem abs_le_of_ofReal {x a c : ℝ} {W : ℝ≥0∞} (h : ENNReal.ofReal |x| ≤ ENNReal.ofReal a * W)
    (hW : W ≤ ENNReal.ofReal c) (hc : 0 ≤ c) : |x| ≤ max a 0 * c := by
  have h1 : ENNReal.ofReal |x| ≤ ENNReal.ofReal (max a 0 * c) := by
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hW)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hc)).1 h1

theorem tendsto_geom (K : Construction N ε) (A C : ℝ) :
    Tendsto (fun m : ℕ => A * (C * ((K.b : ℝ)⁻¹) ^ m)) atTop (𝓝 0) := by
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hb)).const_mul C
  simpa using h.const_mul A

/-- The limit `K_∞`, the decay of `Γ`, `J` uniformly in `m ≤ ∞`, and the convergence `Γ_m → Γ_∞`, `J_m → J_∞`. -/
theorem lim_setup (K : Construction N ε) (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) :
    ∃ (Kinf : Kern) (c C : ℝ), IsKinf K.params Kinf ∧ 0 < c ∧ 0 ≤ C ∧
      (∀ Kq : Kern, (Kq = Kinf ∨ ∃ m, Kq = Kseq K.params m) →
        (∀ e e', |Kq.gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e'))) ∧
        ∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1)))) ∧
      (∀ e e', Tendsto (fun m => (Kseq K.params m).gamma K.params e e') atTop (𝓝 (Kinf.gamma K.params e e'))) ∧
      ∀ e f, Tendsto (fun m => (Kseq K.params m).jmap K.params e f) atTop (𝓝 (Kinf.jmap K.params e f)) := by
  obtain ⟨-, -, c₀, ν₀, C₀, hc₀, hc₀1, hν₀, hC₀, hB, ⟨Kinf, hKinf⟩, ⟨Gh, hGh⟩, hlimK⟩ := hKm
  obtain ⟨hBinf, -, hrate⟩ := hlimK Kinf Gh hKinf hGh
  obtain ⟨cF, CF, hcF, hF⟩ := hFl c₀ ν₀ hc₀ hc₀1 hν₀
  have hmono : ∀ x : ℝ, CF * Real.exp x ≤ max CF 0 * Real.exp x := fun x =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  refine ⟨Kinf, cF, max CF 0, hKinf, hcF, le_max_right _ _, fun Kq hKq => ?_, fun e e' => ?_, fun e f => ?_⟩
  · have hcl : InClass c₀ ν₀ Kq := by
      rcases hKq with rfl | ⟨m, rfl⟩
      · exact hBinf.2.1
      · exact (hB m 0).1.2.1
    have hI := (hF _ hcl).1
    exact ⟨fun e e' => (hI.2.2.2.1 e e').trans (hmono _), fun e f => (hI.2.2.2.2.1 e f).trans (hmono _)⟩
  · refine tendsto_of_abs_le (fun m => abs_le_of_ofReal
      (((hF _ (hB m 0).1.2.1).2.2.2.2.1 Kinf hBinf.2.1).1 e e') (hrate m).1 (by positivity)) (tendsto_geom K _ _)
  · refine tendsto_of_abs_le (fun m => abs_le_of_ofReal
      (((hF _ (hB m 0).1.2.1).2.2.2.2.1 Kinf hBinf.2.1).2.1 e f) (hrate m).1 (by positivity)) (tendsto_geom K _ _)

theorem le_Form_wnorm {l : ℕ} (hl : 1 ≤ l) {ν : ℝ} (hν : 0 ≤ ν) (F : Form N l) (es : Fin l → Link ℤ) :
    (‖F es‖₊ : ℝ≥0∞) ≤ Form.wnorm ν F := by
  set i : Fin l := ⟨0, hl⟩
  refine le_trans ?_ (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin l) => ∑' es : {es : Fin l → Link ℤ // es i = e},
    ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) (es i) i)
  refine le_trans ?_ (ENNReal.le_tsum (⟨es, rfl⟩ : {es' : Fin l → Link ℤ // es' i = es i}))
  exact le_mul_of_one_le_left zero_le (Lib.Misc.one_le_ofReal_exp hν _)

theorem tendsto_actionForms (K : Construction N ε) {n : ℕ} (Fd : PertFlow K n) (h l : ℕ) (es : Fin l → Link ℤ)
    (X : Fin l → Lie N) :
    Tendsto (fun m => actionForms (Fd.W m) h l es X) atTop (𝓝 (actionForms Fd.Winf h l es X)) := by
  unfold actionForms
  by_cases hl : 1 ≤ l
  · by_cases hh : h < n + 1
    · simp only [dif_pos hl, dif_pos hh]
      obtain ⟨c', ν, hc', hν, -, hW⟩ := Fd.isLimit
      obtain ⟨C, hC⟩ := hW l hl
      refine tendsto_of_abs_le (w := fun m => max (C * Real.exp (-(c' * m))) 0 * ∏ i, ‖X i‖) (fun m => ?_) ?_
      · set D := coverForm (Fd.W m ⟨h, hh⟩).a l hl - coverForm (Fd.Winf ⟨h, hh⟩).a l hl
        have h1 : ENNReal.ofReal ‖D es‖ ≤ ENNReal.ofReal (C * Real.exp (-(c' * m))) := by
          exact le_trans (le_of_eq (ENNReal.coe_nnreal_eq ‖D es‖₊).symm) ((le_Form_wnorm hl hν.le D es).trans (hC m ⟨h, hh⟩))
        have h2 : ‖D es‖ ≤ max (C * Real.exp (-(c' * m))) 0 := by
          by_contra hc
          push Not at hc
          have := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right _ _) hc)).2
            (lt_of_le_of_lt (le_max_left _ _) hc)
          exact absurd h1 (not_le.2 this)
        have h3 := (D es).le_opNorm X
        rw [← Real.norm_eq_abs]
        calc ‖coverForm (Fd.W m ⟨h, hh⟩).a l hl es X - coverForm (Fd.Winf ⟨h, hh⟩).a l hl es X‖ = ‖D es X‖ := rfl
          _ ≤ ‖D es‖ * ∏ i, ‖X i‖ := h3
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun i _ => norm_nonneg _)
      · have h0 : Tendsto (fun m : ℕ => C * Real.exp (-(c' * m))) atTop (𝓝 0) := by
          have := (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc')).inv_tendsto_atTop
          simpa [Function.comp_def, Real.exp_neg] using this.const_mul C
        have h1 : Tendsto (fun m : ℕ => max (C * Real.exp (-(c' * m))) 0) atTop (𝓝 0) := by
          simpa using h0.max (tendsto_const_nhds (x := (0 : ℝ)))
        simpa using h1.mul_const (∏ i, ‖X i‖)
    · simp only [dif_pos hl, dif_neg hh]
      exact tendsto_const_nhds
  · simp only [dif_neg hl]
    exact tendsto_const_nhds

theorem tendsto_seed (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (i d : ℕ)
    (s : Fin d → MSlot (FineZ K.b) (Link ℤ) N) :
    Tendsto (fun m => seedZ K H n (actionForms (Fd.W m)) i d s) atTop
      (𝓝 (seedZ K H n (actionForms Fd.Winf) i d s)) := by
  unfold seedZ heatSeed
  refine tendsto_const_nhds.add ?_
  split_ifs
  · refine Tendsto.const_mul _ ?_
    unfold fineSlots
    split_ifs
    · exact tendsto_actionForms K Fd _ _ _ _
    · exact tendsto_const_nhds
  · exact tendsto_const_nhds

end YMFlow.M2.Proofs.FormalZ
