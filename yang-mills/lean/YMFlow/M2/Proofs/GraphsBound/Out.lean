module

public import YMFlow.M2.Proofs.GraphsBound.SubstDiff
public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Taylor.Taylor27

/-!
# GraphsBound: absolute convergence, the outputs and their differences

* `heatConv_of`: the recursion converges absolutely when the kernels have finite norms (the summability conjuncts
  of x.heatops `Trace`, `Join`, `Subst`);
* `heatOut_le`, `heatOut_dsub`: the norm of `G' = d! Σ_k S_J U_{j,k,d}` and of the difference of two of them;
* `slotS_diff_row`, `slotS_diff_col`: the line sums of `slotS J - slotS J'` on `ℤ⁴` for `J - J'` with exponential
  decay (the fine part of `lineNorm_slotS_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsBound

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co R : Type} [DecidableEq Co] [CommRing R] [CoordAbs R] [CoordAbsLaws R]

/-- The difference of two outputs. -/
theorem heatOut_dsub (hO : HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {r mS mD B e t : ℝ} (hr : 0 ≤ r)
    (hmS0 : 0 ≤ mS) (hmD0 : 0 ≤ mD) (hB0 : 0 ≤ B) (he0 : 0 ≤ e) (ht0 : 0 ≤ t) {Γ Γ' : Fi → Fi → ℝ}
    {J J' : Fi → Co → ℝ} {Y Y' : ℕ → (d : ℕ) → MKern Fi Co N d}
    (hmS : lineNorm pos (pos ∘ Sum.inr) r (slotS J) ≤ ENNReal.ofReal mS)
    (hmS' : lineNorm pos (pos ∘ Sum.inr) r (slotS J') ≤ ENNReal.ofReal mS)
    (hrowD : ∀ u, ∑' c, eW pos r u c * ‖slotS J u c - slotS J' u c‖ₑ ≤ ENNReal.ofReal (mD * t))
    (hcolD : ∀ c, ∑' u, eW pos r u c * ‖slotS J u c - slotS J' u c‖ₑ ≤ ENNReal.ofReal (mD * t))
    {j l Kc : ℕ} (hK : heatKmax j ≤ Kc)
    (hU : ∀ a ≤ Kc, kernANorm pos r (heatU Γ Y j a l) ≤ ENNReal.ofReal B)
    (hU' : ∀ a ≤ Kc, kernANorm pos r (heatU Γ' Y' j a l) ≤ ENNReal.ofReal B)
    (hUU : ∀ a ≤ Kc, kernANorm pos r (fun u => heatU Γ Y j a l u - heatU Γ' Y' j a l u) ≤
      ENNReal.ofReal (e * t)) :
    kernANorm (pos ∘ Sum.inr) r (fun s => heatOut Γ J Y j l s - heatOut Γ' J' Y' j l s) ≤
      ENNReal.ofReal ((l.factorial : ℝ) * (((Kc : ℝ) + 1) *
        ((mS ^ l * e + l * (mD * (2 * mS) ^ (l - 1)) * B) * t))) := by
  have hl : (0 : ℝ) ≤ l.factorial := by positivity
  have hSm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmS
  have e1 : (fun s => heatOut Γ J Y j l s - heatOut Γ' J' Y' j l s) = fun s => (l.factorial : ℝ) *
      ∑ k ∈ Finset.range (heatKmax j + 1), (MKern.substJ J (heatU Γ Y j k l) s -
        MKern.substJ J' (heatU Γ' Y' j k l) s) := by
    funext s
    simp only [heatOut]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [e1]
  refine (Lib.Resolvent.kernANorm_smul_le _ r _ _).trans ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hl, ENNReal.ofReal_mul hl]
  refine mul_le_mul' le_rfl ((Lib.Resolvent.kernANorm_sum_card_le _ r _ _
    (β := (mS ^ l * e + l * (mD * (2 * mS) ^ (l - 1)) * B) * t) fun k hk => ?_).trans ?_)
  · have hk' : k ≤ Kc := by have := Finset.mem_range.1 hk; omega
    have hUf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU k hk')
    have hUf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU' k hk')
    have e2 : (fun s => MKern.substJ J (heatU Γ Y j k l) s - MKern.substJ J' (heatU Γ' Y' j k l) s) =
        fun s => MKern.substJ J (fun u => heatU Γ Y j k l u - heatU Γ' Y' j k l u) s +
          (MKern.substJ J (heatU Γ' Y' j k l) s - MKern.substJ J' (heatU Γ' Y' j k l) s) := by
      funext s
      simp only [MKern.substJ]
      have hsub : ∑' e, substTerm J (fun u => heatU Γ Y j k l u - heatU Γ' Y' j k l u) s e =
          ∑' e, substTerm J (heatU Γ Y j k l) s e - ∑' e, substTerm J (heatU Γ' Y' j k l) s e := by
        rw [← (((hO.2.2.1 Fi Co R pos r J l _ hr).2 hSm hUf s).of_abs.tsum_sub
          ((hO.2.2.1 Fi Co R pos r J l _ hr).2 hSm hUf' s).of_abs)]
        exact tsum_congr fun e => by simp only [substTerm]; ring
      rw [hsub]
      ring
    rw [e2]
    refine (Lib.Taylor.kernANorm_add_le _ r _ _).trans ?_
    have h1 : kernANorm (pos ∘ Sum.inr) r (MKern.substJ J (fun u => heatU Γ Y j k l u - heatU Γ' Y' j k l u)) ≤
        ENNReal.ofReal (mS ^ l * e * t) := by
      refine ((hO.2.2.1 Fi Co R pos r J l _ hr).1.trans (mul_le_mul' (pow_le_pow_left' hmS l) (hUU k hk'))).trans ?_
      rw [← ENNReal.ofReal_pow hmS0, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    have h2 := substJ_dsub hO pos hr J J' (heatU Γ' Y' j k l) hrowD hcolD hmS hmS' ENNReal.ofReal_ne_top hUf'
    have h2' : kernANorm (pos ∘ Sum.inr) r (fun s => MKern.substJ J (heatU Γ' Y' j k l) s -
        MKern.substJ J' (heatU Γ' Y' j k l) s) ≤ ENNReal.ofReal (l * (mD * (2 * mS) ^ (l - 1)) * B * t) := by
      refine h2.trans ((mul_le_mul' le_rfl (hU' k hk')).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    refine (add_le_add h1 h2').trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Finset.card_range]
    exact_mod_cast (by omega : heatKmax j + 1 ≤ Kc + 1)

/-! ## The line sums of `slotS J - slotS J'` on `ℤ⁴` -/

theorem slotS_diff_row {b : ℕ} (hb : b ≠ 0) {J J' : Link ℤ → Link ℤ → ℝ} {c₀ C₀ ρ : ℝ} (hρ : ρ < c₀)
    (hC : 0 ≤ C₀) (hJ : ∀ e f, |J e f - J' e f| ≤ C₀ * Real.exp (-(c₀ * pdist e.1 (coarseZ b f.1))))
    (u : FineZ b ⊕ Link ℤ) :
    ∑' c, eW (posZ b) ρ u c * ‖slotS (fun (x : FineZ b) (c : Link ℤ) => J x.1 c) u c - slotS (fun (x : FineZ b) (c : Link ℤ) => J' x.1 c) u c‖ₑ ≤
      ENNReal.ofReal (4 * C₀ * Lib.Misc.Sp (c₀ - ρ)) := by
  have ha : 0 < c₀ - ρ := by linarith
  rcases u with x | c'
  · calc ∑' c : Link ℤ, eW (posZ b) ρ (Sum.inl x) c * ‖J x.1 c - J' x.1 c‖ₑ
        ≤ ∑' c : Link ℤ, ENNReal.ofReal C₀ *
            ENNReal.ofReal (Real.exp (-((c₀ - ρ) * (pdist x.1.1 (coarseZ b c.1) : ℝ)))) :=
          ENNReal.tsum_le_tsum fun c => Lib.Series.weight_le hC (hJ x.1 c)
      _ ≤ ENNReal.ofReal C₀ * (4 * ENNReal.ofReal (Lib.Misc.Sp (c₀ - ρ))) := by
          rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (Lib.Series.tsum_coarse_le hb ha _) _
      _ = _ := by
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hC]
          congr 1; ring
  · simp [slotS]

theorem slotS_diff_col {b : ℕ} {J J' : Link ℤ → Link ℤ → ℝ} {c₀ C₀ ρ : ℝ} (hρ : ρ < c₀)
    (hC : 0 ≤ C₀) (hJ : ∀ e f, |J e f - J' e f| ≤ C₀ * Real.exp (-(c₀ * pdist e.1 (coarseZ b f.1))))
    (c : Link ℤ) :
    ∑' u, eW (posZ b) ρ u c * ‖slotS (fun (x : FineZ b) (c : Link ℤ) => J x.1 c) u c - slotS (fun (x : FineZ b) (c : Link ℤ) => J' x.1 c) u c‖ₑ ≤
      ENNReal.ofReal (4 * C₀ * Lib.Misc.Sp (c₀ - ρ)) := by
  have ha : 0 < c₀ - ρ := by linarith
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have h0 : ∑' c' : Link ℤ, eW (posZ b) ρ (Sum.inr c') c *
      ‖slotS (fun (x : FineZ b) (c : Link ℤ) => J x.1 c) (Sum.inr c') c - slotS (fun (x : FineZ b) (c : Link ℤ) => J' x.1 c) (Sum.inr c') c‖ₑ = 0 := by
    simp [slotS]
  rw [h0, add_zero]
  calc ∑' x : FineZ b, eW (posZ b) ρ (Sum.inl x) c * ‖J x.1 c - J' x.1 c‖ₑ
      ≤ ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (ρ * (pdist e.1 (coarseZ b c.1) : ℝ))) * ‖J e c - J' e c‖ₑ :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun e : Link ℤ => ENNReal.ofReal (Real.exp (ρ * (pdist e.1 (coarseZ b c.1) : ℝ))) * ‖J e c - J' e c‖ₑ)
    _ ≤ ∑' e : Link ℤ, ENNReal.ofReal C₀ *
          ENNReal.ofReal (Real.exp (-((c₀ - ρ) * (pdist (coarseZ b c.1) e.1 : ℝ)))) :=
        ENNReal.tsum_le_tsum fun e => by
          rw [Lib.LatticeSym.pdist_comm' (coarseZ b c.1)]
          exact Lib.Series.weight_le hC (hJ e c)
    _ = _ := by
        rw [ENNReal.tsum_mul_left, Lib.Series.tsum_ofReal_exp_link ha, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hC]
        congr 1; ring

end YMFlow.M2.Proofs.GraphsBound
