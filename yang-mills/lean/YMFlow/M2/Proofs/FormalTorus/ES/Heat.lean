module

public import YMFlow.M2.Proofs.FormalTorus.FZ.Lin2
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc05

/-!
# x.formaltorus, helper: the change of the heat semigroup with the covariance

For two covariances `Γp, Γ` bounded by `Ge` with `|Γp - Γ|(x, y) ≤ δ e^{κ(|x| + |y|)}`, the difference of the heat
semigroups has a majorant `dheat` whose anchored norm at the rate `ν'` is at most `δ` times the norm at the rate
`ν ≥ ν' + 2κ` of the input: the growing factor is paid by the two contracted slots.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalTorus.ES

open YMFlow YMFlow.M2 FZ

variable {N : ℕ} {Fi Co : Type}

/-- The majorant `δ e^{κ(|x| + |y|)}` of the change of the covariance. -/
def Er (pos : Fi ⊕ Co → Pt ℤ) (κ : ℝ) (δ : ℝ≥0∞) (x y : Fi) : ℝ≥0∞ :=
  δ * ENNReal.ofReal (Real.exp (κ * ((pdist (pos (Sum.inl x)) 0 + pdist (pos (Sum.inl y)) 0 : ℕ) : ℝ)))

theorem wt_trace_le (pos : Fi ⊕ Co → Pt ℤ) {ν ν' κ : ℝ} (hν' : 0 ≤ ν') (hκ : 0 ≤ κ) (h : ν' + 2 * κ ≤ ν) (ρ : ℕ)
    {d : ℕ} (t : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N) :
    Lib.Majorant.wt pos ν' ρ s * ENNReal.ofReal (Real.exp (κ * ((pdist (pos (Sum.inl t.1)) 0 +
      pdist (pos (Sum.inl t.2.1)) 0 : ℕ) : ℝ))) ≤ Lib.Majorant.wt pos ν ρ (traceArg t s) := by
  unfold Lib.Majorant.wt
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  set R := max ρ (Lib.Majorant.rad pos (traceArg t s))
  have h1 : max ρ (Lib.Majorant.rad pos s) ≤ R := max_le_max le_rfl (Lib.Majorant.rad_traceArg pos t s)
  have h2 : pdist (pos (Sum.inl t.1)) 0 ≤ R := le_max_of_le_right (by
    unfold traceArg; rw [Lib.Majorant.rad_cons]; exact le_max_left _ _)
  have h3 : pdist (pos (Sum.inl t.2.1)) 0 ≤ R := le_max_of_le_right (by
    unfold traceArg; rw [Lib.Majorant.rad_cons, Lib.Majorant.rad_cons]; exact le_max_of_le_right (le_max_left _ _))
  have h1' : ((max ρ (Lib.Majorant.rad pos s) : ℕ) : ℝ) ≤ R := by exact_mod_cast h1
  have h2' : (pdist (pos (Sum.inl t.1)) 0 : ℝ) ≤ R := by exact_mod_cast h2
  have h3' : (pdist (pos (Sum.inl t.2.1)) 0 : ℝ) ≤ R := by exact_mod_cast h3
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  push_cast at h1' ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1' hν', mul_le_mul_of_nonneg_left h2' hκ,
    mul_le_mul_of_nonneg_left h3' hκ, mul_le_mul_of_nonneg_right h hR]

theorem AN_etr_Er (pos : Fi ⊕ Co → Pt ℤ) {ν ν' κ : ℝ} (hν' : 0 ≤ ν') (hκ : 0 ≤ κ) (h : ν' + 2 * κ ≤ ν) (ρ : ℕ)
    (δ : ℝ≥0∞) {d : ℕ} (Φ : Lib.Majorant.EK (Fi ⊕ Co) N (d + 2)) :
    Lib.Majorant.AN pos ν' ρ (Lib.Majorant.etr (Er pos κ δ) Φ) ≤ δ * Lib.Majorant.AN pos ν ρ Φ := by
  unfold Lib.Majorant.AN Lib.Majorant.etr
  calc ∑' s, Lib.Majorant.wt pos ν' ρ s * ∑' t : Fi × Fi × LieIdx N, Er pos κ δ t.1 t.2.1 * Φ (traceArg t s)
      ≤ ∑' s, ∑' t : Fi × Fi × LieIdx N, δ * (Lib.Majorant.wt pos ν ρ (traceArg t s) * Φ (traceArg t s)) := by
        refine ENNReal.tsum_le_tsum fun s => ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun t => ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul_left
          (wt_trace_le pos hν' hκ h ρ t s) (Φ (traceArg t s))) δ)
        unfold Er; ring
    _ = ∑' t : Fi × Fi × LieIdx N, ∑' s, δ * (Lib.Majorant.wt pos ν ρ (traceArg t s) * Φ (traceArg t s)) :=
        ENNReal.tsum_comm
    _ = ∑' p : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N),
          δ * (Lib.Majorant.wt pos ν ρ (traceArg p.1 p.2) * Φ (traceArg p.1 p.2)) :=
        (ENNReal.tsum_prod (f := fun t s => δ * (Lib.Majorant.wt pos ν ρ (traceArg t s) * Φ (traceArg t s)))).symm
    _ = δ * ∑' p : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N),
          Lib.Majorant.wt pos ν ρ (traceArg p.1 p.2) * Φ (traceArg p.1 p.2) := ENNReal.tsum_mul_left
    _ ≤ δ * ∑' u, Lib.Majorant.wt pos ν ρ u * Φ u :=
        mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective Lib.Misc.traceArg_injective
          (fun u => Lib.Majorant.wt pos ν ρ u * Φ u)) _

theorem AN_add {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (ρ : ℕ) {d : ℕ} (Φ Ψ : Lib.Majorant.EK X N d) :
    Lib.Majorant.AN pos ν ρ (fun s => Φ s + Ψ s) = Lib.Majorant.AN pos ν ρ Φ + Lib.Majorant.AN pos ν ρ Ψ := by
  unfold Lib.Majorant.AN
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun s => mul_add _ _ _

theorem AN_rate {X : Type} (pos : X → Pt ℤ) {ν ν' : ℝ} (h : ν' ≤ ν) (ρ : ℕ) {d : ℕ} (Φ : Lib.Majorant.EK X N d) :
    Lib.Majorant.AN pos ν' ρ Φ ≤ Lib.Majorant.AN pos ν ρ Φ :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))) _

theorem FN_rate {X : Type} (pos : X → Pt ℤ) {ν ν' : ℝ} (h : ν' ≤ ν) (P : (d : ℕ) → Lib.Majorant.EK X N d) :
    Lib.Majorant.FN pos ν' P ≤ Lib.Majorant.FN pos ν P := ENNReal.tsum_le_tsum fun _ => AN_rate pos h 0 _

/-- One step of `𝓛` in degree at most `D`, from a bound of the trace. -/
theorem AN_elapF_of (pos : Fi ⊕ Co → Pt ℤ) (ν : ℝ) (ρ : ℕ) (G : Fi → Fi → ℝ≥0∞) {P : Lib.Majorant.EF Fi Co N} {D : ℕ}
    (hP : P.DegLE D) (d : ℕ) {A : ℝ≥0∞} (h : Lib.Majorant.AN pos ν ρ (Lib.Majorant.etr G (Lib.Majorant.esym (P (d + 2)))) ≤ A) :
    Lib.Majorant.AN pos ν ρ (Lib.Majorant.elapF G P d) ≤ (D : ℝ≥0∞) ^ 2 * A := by
  by_cases hd : d + 2 ≤ D
  · unfold Lib.Majorant.elapF
    rw [Lib.Majorant.AN_const_mul]
    exact mul_le_mul' (Lib.Majorant.lapc_le hd) h
  · rw [Lib.Majorant.elapF_zero_of G P d (hP _ (by omega)), Lib.Majorant.AN_zero]
    exact zero_le

/-! ## The majorant -/

/-- The majorant of `𝓛_p^k - 𝓛^k`. -/
def eW (Ge E : Fi → Fi → ℝ≥0∞) (Φ : Lib.Majorant.EF Fi Co N) : ℕ → Lib.Majorant.EF Fi Co N
  | 0 => fun _ _ => 0
  | k + 1 => fun d s => Lib.Majorant.elapF Ge (eW Ge E Φ k) d s + Lib.Majorant.elapF E ((Lib.Majorant.elapF Ge)^[k] Φ) d s

theorem eW_zero_of (Ge E : Fi → Fi → ℝ≥0∞) (Φ : Lib.Majorant.EF Fi Co N) :
    ∀ k d, Φ (d + 2 * k) = 0 → eW Ge E Φ k d = 0
  | 0, _, _ => rfl
  | k + 1, d, h => by
    have h' : Φ (d + 2 + 2 * k) = 0 := by rw [show d + 2 + 2 * k = d + 2 * (k + 1) by ring]; exact h
    funext s
    show Lib.Majorant.elapF Ge (eW Ge E Φ k) d s + Lib.Majorant.elapF E ((Lib.Majorant.elapF Ge)^[k] Φ) d s = 0
    rw [Lib.Majorant.elapF_zero_of Ge _ d (eW_zero_of Ge E Φ k (d + 2) h'),
      Lib.Majorant.elapF_zero_of E _ d (Lib.Majorant.iterate_elapF_zero_of Ge Φ k (d + 2) h')]
    simp

/-- The majorant of the difference of the heat semigroups. -/
def dheat (Ge E : Fi → Fi → ℝ≥0∞) (Φ : Lib.Majorant.EF Fi Co N) : Lib.Majorant.EF Fi Co N := fun d s =>
  ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * eW Ge E (fun d => Lib.Majorant.esym (Φ d)) k d s

theorem AN_eW_le (pos : Fi ⊕ Co → Pt ℤ) {ν ν' κ : ℝ} (hν' : 0 ≤ ν') (hκ : 0 ≤ κ) (h : ν' + 2 * κ ≤ ν) (ρ : ℕ)
    (Ge : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞} (hG : ∀ x y, Ge x y ≤ g) (δ : ℝ≥0∞) (D : ℕ) (Φ : Lib.Majorant.EF Fi Co N)
    (hΦ : Φ.DegLE D) : ∀ k d, Lib.Majorant.AN pos ν' ρ (eW Ge (Er pos κ δ) Φ k d) ≤
      δ * k * (((D : ℝ≥0∞) ^ 2 * (g + 1)) ^ k * Lib.Majorant.AN pos ν ρ (Φ (d + 2 * k))) := by
  intro k
  induction k with
  | zero => intro d; rw [show eW Ge (Er pos κ δ) Φ 0 d = 0 from rfl, Lib.Majorant.AN_zero]; exact zero_le
  | succ k ih =>
    intro d
    have hW : (eW Ge (Er pos κ δ) Φ k).DegLE D := fun e he => eW_zero_of _ _ Φ k e (hΦ _ (by omega))
    have hV : Lib.Majorant.EF.DegLE ((Lib.Majorant.elapF Ge)^[k] Φ) D := fun e he => Lib.Majorant.iterate_elapF_zero_of _ Φ k e (hΦ _ (by omega))
    set a := (D : ℝ≥0∞) ^ 2 * (g + 1)
    set A := Lib.Majorant.AN pos ν ρ (Φ (d + 2 * (k + 1)))
    have hA : Lib.Majorant.AN pos ν ρ (Φ (d + 2 + 2 * k)) = A := by rw [show d + 2 + 2 * k = d + 2 * (k + 1) by ring]
    have h1 : Lib.Majorant.AN pos ν' ρ (Lib.Majorant.elapF Ge (eW Ge (Er pos κ δ) Φ k) d) ≤ (D : ℝ≥0∞) ^ 2 * (g * (δ * k * (a ^ k * A))) := by
      refine AN_elapF_of pos ν' ρ Ge hW d ((Lib.Majorant.AN_etr_le pos hν' ρ Ge hG _).trans (mul_le_mul_right ?_ _))
      rw [← hA]
      exact (Lib.Majorant.AN_esym_le pos ν' ρ _).trans (ih (d + 2))
    have h2 : Lib.Majorant.AN pos ν' ρ (Lib.Majorant.elapF (Er pos κ δ) ((Lib.Majorant.elapF Ge)^[k] Φ) d) ≤ (D : ℝ≥0∞) ^ 2 * (δ * (a ^ k * A)) := by
      refine AN_elapF_of pos ν' ρ _ hV d ((AN_etr_Er pos hν' hκ h ρ δ _).trans (mul_le_mul_right ?_ _))
      refine (Lib.Majorant.AN_esym_le pos ν ρ _).trans ((Lib.Majorant.AN_iterate_le pos (by linarith) ρ Ge hG D Φ hΦ k (d + 2)).trans ?_)
      rw [hA]
      exact mul_le_mul_left (pow_le_pow_left₀ zero_le (mul_le_mul_right le_self_add _) k) _
    have e1 : Lib.Majorant.AN pos ν' ρ (eW Ge (Er pos κ δ) Φ (k + 1) d) =
        Lib.Majorant.AN pos ν' ρ (Lib.Majorant.elapF Ge (eW Ge (Er pos κ δ) Φ k) d) + Lib.Majorant.AN pos ν' ρ (Lib.Majorant.elapF (Er pos κ δ) ((Lib.Majorant.elapF Ge)^[k] Φ) d) :=
      AN_add pos ν' ρ _ _
    rw [e1]
    refine (add_le_add h1 h2).trans ?_
    have hD2 : (D : ℝ≥0∞) ^ 2 * g ≤ a := mul_le_mul_right le_self_add _
    have hD1 : (D : ℝ≥0∞) ^ 2 ≤ a := le_mul_of_one_le_right zero_le le_add_self
    calc (D : ℝ≥0∞) ^ 2 * (g * (δ * k * (a ^ k * A))) + (D : ℝ≥0∞) ^ 2 * (δ * (a ^ k * A))
        = ((D : ℝ≥0∞) ^ 2 * g) * (δ * k * (a ^ k * A)) + (D : ℝ≥0∞) ^ 2 * (δ * (a ^ k * A)) := by ring
      _ ≤ a * (δ * k * (a ^ k * A)) + a * (δ * (a ^ k * A)) :=
          add_le_add (mul_le_mul_left hD2 _) (mul_le_mul_left hD1 _)
      _ = δ * ((k + 1 : ℕ) : ℝ≥0∞) * (a ^ (k + 1) * A) := by push_cast; ring

theorem AN_dheat_le (pos : Fi ⊕ Co → Pt ℤ) {ν ν' κ : ℝ} (hν' : 0 ≤ ν') (hκ : 0 ≤ κ) (h : ν' + 2 * κ ≤ ν) (ρ : ℕ)
    (Ge : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞} (hG : ∀ x y, Ge x y ≤ g) (δ : ℝ≥0∞) (D : ℕ) (Φ : Lib.Majorant.EF Fi Co N)
    (hΦ : Φ.DegLE D) (d : ℕ) : Lib.Majorant.AN pos ν' ρ (dheat Ge (Er pos κ δ) Φ d) ≤
      δ * D * ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * (g + 1)) ^ k * Lib.Majorant.AN pos ν ρ (Φ (d + 2 * k)) := by
  have hS := (@Lib.Majorant.esym_degLE _ _ _ Φ D hΦ)
  have e1 : Lib.Majorant.AN pos ν' ρ (dheat Ge (Er pos κ δ) Φ d) = ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
      Lib.Majorant.AN pos ν' ρ (eW Ge (Er pos κ δ) (fun d => Lib.Majorant.esym (Φ d)) k d) := by
    unfold Lib.Majorant.AN dheat
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun k => tsum_congr fun s => by ring
  rw [e1, tsum_eq_sum (s := Finset.range (D + 1)), Finset.mul_sum]
  · refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    calc (k.factorial : ℝ≥0∞)⁻¹ * Lib.Majorant.AN pos ν' ρ (eW Ge (Er pos κ δ) (fun d => Lib.Majorant.esym (Φ d)) k d)
        ≤ 1 * (δ * k * (((D : ℝ≥0∞) ^ 2 * (g + 1)) ^ k * Lib.Majorant.AN pos ν ρ (Lib.Majorant.esym (Φ (d + 2 * k))))) :=
          mul_le_mul' (ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero))
            (AN_eW_le pos hν' hκ h ρ Ge hG δ D _ hS k d)
      _ ≤ δ * D * (((D : ℝ≥0∞) ^ 2 * (g + 1)) ^ k * Lib.Majorant.AN pos ν ρ (Φ (d + 2 * k))) := by
          rw [one_mul]
          exact mul_le_mul' (mul_le_mul_right (by exact_mod_cast (by omega : k ≤ D)) _)
            (mul_le_mul_right (Lib.Majorant.AN_esym_le pos ν ρ _) _)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [eW_zero_of _ _ _ k d (hS _ (by omega)), Lib.Majorant.AN_zero, mul_zero]

theorem dheat_zero_of (Ge E : Fi → Fi → ℝ≥0∞) (Φ : Lib.Majorant.EF Fi Co N) (d : ℕ) (hΦ : ∀ e, d ≤ e → Φ e = 0) :
    dheat Ge E Φ d = 0 := by
  funext s
  have h : ∀ k, eW Ge E (fun d => Lib.Majorant.esym (Φ d)) k d = 0 := fun k =>
    eW_zero_of _ _ _ k d (by simp [hΦ (d + 2 * k) (by omega), Lib.Majorant.esym_zero])
  simp [dheat, h]

theorem FN_dheat_le (pos : Fi ⊕ Co → Pt ℤ) {ν ν' κ : ℝ} (hν' : 0 ≤ ν') (hκ : 0 ≤ κ) (h : ν' + 2 * κ ≤ ν)
    (Ge : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞} (hG : ∀ x y, Ge x y ≤ g) (δ : ℝ≥0∞) (D : ℕ) (Φ : Lib.Majorant.EF Fi Co N)
    (hΦ : Φ.DegLE D) : Lib.Majorant.FN pos ν' (dheat Ge (Er pos κ δ) Φ) ≤ δ * D * (Lib.Majorant.heatC D (g + 1) * Lib.Majorant.FN pos ν Φ) := by
  unfold Lib.Majorant.FN Lib.Majorant.heatC
  refine (ENNReal.tsum_le_tsum fun d => AN_dheat_le pos hν' hκ h 0 Ge hG δ D Φ hΦ d).trans ?_
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.sum_mul]
  refine mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
    (fun a b h => by simpa using h) (fun d => Lib.Majorant.AN pos ν 0 (Φ d))) _

/-! ## Domination -/

theorem sym_sub {d : ℕ} (F F' : MKern Fi Co N d) : MKern.sym (F - F') = MKern.sym F - MKern.sym F' := by
  funext s
  simp [MKern.sym, Finset.sum_sub_distrib, mul_sub]

theorem enorm_mul_sub_le {a b u v : ℝ} {A E U V : ℝ≥0∞} (ha : ‖a‖ₑ ≤ A) (hab : ‖a - b‖ₑ ≤ E) (hu : ‖u - v‖ₑ ≤ U)
    (hv : ‖v‖ₑ ≤ V) : ‖a * u - b * v‖ₑ ≤ A * U + E * V := by
  rw [show a * u - b * v = a * (u - v) + (a - b) * v by ring]
  exact (enorm_add_le _ _).trans (add_le_add (Lib.Majorant.enorm_mul_le_of ha hu) (Lib.Majorant.enorm_mul_le_of hab hv))

/-- One step `𝓛_p U - 𝓛 V`. -/
theorem lapF_diff (Γp Γ : Fi → Fi → ℝ) (Ge E : Fi → Fi → ℝ≥0∞) (hGp : ∀ x y, ‖Γp x y‖ₑ ≤ Ge x y)
    (hG : ∀ x y, ‖Γ x y‖ₑ ≤ Ge x y) (hE : ∀ x y, ‖Γp x y - Γ x y‖ₑ ≤ E x y) {g : ℝ≥0∞} (hg : ∀ x y, Ge x y ≤ g)
    (hg' : g ≠ ⊤) (U V : MFam Fi Co N) (Φ Ψ : Lib.Majorant.EF Fi Co N) (hU : ∀ d s, ‖U d s‖ₑ ≤ Φ d s)
    (hV : ∀ d s, ‖V d s‖ₑ ≤ Φ d s) (hUV : ∀ d s, ‖U d s - V d s‖ₑ ≤ Ψ d s) (hT : ∀ d, Lib.Majorant.TS (Φ d) ≠ ⊤) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) :
    ‖MFam.lapF Γp U d s - MFam.lapF Γ V d s‖ₑ ≤ Lib.Majorant.elapF Ge Ψ d s + Lib.Majorant.elapF E Φ d s := by
  have hT' := ne_top_of_le_ne_top (hT (d + 2)) (Lib.Majorant.TS_esym_le (Φ (d + 2)))
  have h1 := Lib.Majorant.trace_summable Γp Ge hGp hg hg' _ _ (Lib.Majorant.msym_le _ _ (hU (d + 2))) hT' s
  have h2 := Lib.Majorant.trace_summable Γ Ge hG hg hg' _ _ (Lib.Majorant.msym_le _ _ (hV (d + 2))) hT' s
  have h3 : ∀ u, ‖(U (d + 2)).sym u - (V (d + 2)).sym u‖ₑ ≤ Lib.Majorant.esym (Ψ (d + 2)) u := fun u => by
    have h := Lib.Majorant.msym_le (U (d + 2) - V (d + 2)) (Ψ (d + 2)) (fun u => hUV (d + 2) u) u
    rw [sym_sub] at h
    exact h
  simp only [MFam.lapF, MKern.lap, MKern.trace, Lib.Majorant.elapF, Lib.Majorant.etr]
  rw [← mul_sub, ← Summable.tsum_sub h1 h2, ← mul_add, ← ENNReal.tsum_add]
  refine Lib.Majorant.enorm_mul_le_of (le_of_eq ?_) (Lib.Majorant.enorm_tsum_le_of fun t =>
    enorm_mul_sub_le (hGp _ _) (hE _ _) (h3 _) (Lib.Majorant.msym_le _ _ (hV (d + 2)) _))
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]

theorem iter_diff (Γp Γ : Fi → Fi → ℝ) (Ge E : Fi → Fi → ℝ≥0∞) (hGp : ∀ x y, ‖Γp x y‖ₑ ≤ Ge x y)
    (hG : ∀ x y, ‖Γ x y‖ₑ ≤ Ge x y) (hE : ∀ x y, ‖Γp x y - Γ x y‖ₑ ≤ E x y) {g : ℝ≥0∞} (hg : ∀ x y, Ge x y ≤ g)
    (hg' : g ≠ ⊤) (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N) (hP : ∀ d s, ‖P d s‖ₑ ≤ Φ d s)
    (hT : ∀ k d, Lib.Majorant.TS (((Lib.Majorant.elapF Ge)^[k] Φ) d) ≠ ⊤) :
    ∀ k d s, ‖((MFam.lapF Γp)^[k] P) d s - ((MFam.lapF Γ)^[k] P) d s‖ₑ ≤ eW Ge E Φ k d s
  | 0, d, s => by simp
  | k + 1, d, s => by
    rw [iterate_succ_apply', iterate_succ_apply']
    exact lapF_diff Γp Γ Ge E hGp hG hE hg hg' _ _ _ _ (Lib.Majorant.iterate_lapF_le Γp Ge hGp P Φ hP k)
      (Lib.Majorant.iterate_lapF_le Γ Ge hG P Φ hP k) (iter_diff Γp Γ Ge E hGp hG hE hg hg' P Φ hP hT k) (hT k) d s

/-- `|T_t^{Γp} P - T_t^Γ P| ≤ dheat` for `|t| ≤ 1`. -/
theorem heat_diff (pos : Fi ⊕ Co → Pt ℤ) (Γp Γ : Fi → Fi → ℝ) (Ge E : Fi → Fi → ℝ≥0∞)
    (hGp : ∀ x y, ‖Γp x y‖ₑ ≤ Ge x y) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ Ge x y) (hE : ∀ x y, ‖Γp x y - Γ x y‖ₑ ≤ E x y)
    {g : ℝ≥0∞} (hg : ∀ x y, Ge x y ≤ g) (hg' : g ≠ ⊤) (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N)
    (hP : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hF : Lib.Majorant.FN pos 0 Φ ≠ ⊤) {t : ℝ} (ht : |t| ≤ 1) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) : ‖MFam.heat Γp t P d s - MFam.heat Γ t P d s‖ₑ ≤ dheat Ge E Φ d s := by
  rw [Lib.Majorant.heat_eq_sum Γp Ge hGp P Φ hP hΦ, Lib.Majorant.heat_eq_sum Γ Ge hG P Φ hP hΦ, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine (Lib.Majorant.enorm_sum_le_of (A := fun k => (k.factorial : ℝ≥0∞)⁻¹ * eW Ge E (fun d => Lib.Majorant.esym (Φ d)) k d s) _
    fun k => Lib.Majorant.enorm_mul_le_of ?_ ?_).trans (ENNReal.sum_le_tsum _)
  · rw [div_eq_mul_inv]
    refine (Lib.Majorant.enorm_mul_le_of (b := ((k.factorial : ℕ) : ℝ)⁻¹) (B := (k.factorial : ℝ≥0∞)⁻¹) (A := 1) ?_
      (Lib.Majorant.enorm_natCast_inv _)).trans (le_of_eq (one_mul _))
    rw [enorm_pow, Real.enorm_eq_ofReal_abs]
    exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 ht)
  · exact iter_diff Γp Γ Ge E hGp hG hE hg hg' P.symF _ (fun d s => Lib.Majorant.msym_le _ _ (hP d) s)
      (Lib.Majorant.TS_iter_ne_top pos Ge hg hg' hΦ hF) k d s

end YMFlow.M2.Proofs.FormalTorus.ES
