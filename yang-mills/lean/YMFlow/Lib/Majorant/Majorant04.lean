module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02

/-!
# YMFlow.Lib.Majorant.Majorant04

Library subject `Majorant`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.FormalZ.Lattice`
- `YMFlow.M2.Proofs.FormalZ.Norm1`
- `YMFlow.M2.Proofs.FormalZ.Norm3`
- `YMFlow.M2.Proofs.FormalZ.Fin1`
- `YMFlow.M2.Proofs.FormalZ.Lin1`
- `YMFlow.M2.Proofs.FormalZ.Conv`
- `YMFlow.M2.Proofs.FormalZ.Conv2`
- `YMFlow.M2.Proofs.FormalZ.Lin2`
- `YMFlow.M2.Proofs.FormalZ.Norm2`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The constant of the row sums. -/
def mGc (c C : ℝ) : ℝ≥0∞ := ENNReal.ofReal C * (4 * ENNReal.ofReal (YMFlow.Lib.Misc.Sp (c / 2)))

theorem mGc_ne_top (c C : ℝ) : mGc c C ≠ ⊤ := by
  unfold mGc; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

theorem one_le_wt {X : Type} (pos : X → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (ρ : ℕ) {d : ℕ} (s : Fin d → X × LieIdx N) :
    1 ≤ wt pos ν ρ s := YMFlow.Lib.Misc.one_le_ofReal_exp hν _

theorem le_AN {X : Type} (pos : X → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (ρ : ℕ) {d : ℕ} (Φ : EK X N d)
    (s : Fin d → X × LieIdx N) : Φ s ≤ AN pos ν ρ Φ :=
  (le_mul_of_one_le_left zero_le (one_le_wt pos hν ρ s)).trans
    (ENNReal.le_tsum (f := fun s => wt pos ν ρ s * Φ s) s)

/-- A tuple of `p + p'` slots as its first `p` and its last `p'` slots. -/
def splitEquiv {p p' d : ℕ} (h : p + p' = d) :
    (Fin d → MSlot Fi Co N) ≃ (Fin p → MSlot Fi Co N) × (Fin p' → MSlot Fi Co N) where
  toFun s := (splitL h s, splitR h s)
  invFun q := fun k => Fin.append q.1 q.2 (Fin.cast h.symm k)
  left_inv s := by
    funext k
    rcases YMFlow.Lib.Misc.fin_split h k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [splitL]
    · simp [splitR]
  right_inv q := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [splitL]
    · simp [splitR]

theorem rad_split (pos : Fi ⊕ Co → Pt ℤ) {p p' d : ℕ} (h : p + p' = d) (s : Fin d → MSlot Fi Co N) :
    rad pos s ≤ max (rad pos (splitL h s)) (rad pos (splitR h s)) := by
  refine rad_le pos s fun k => ?_
  rcases YMFlow.Lib.Misc.fin_split h k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact le_max_of_le_left (le_rad pos (splitL h s) i)
  · exact le_max_of_le_right (le_rad pos (splitR h s) i)

theorem wt_MG_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) {p p' d : ℕ} (h : p + p' = d)
    (s : Fin d → MSlot Fi Co N) (x y : Fi) :
    wt pos ν 0 s ≤ wt pos ν (pdist (pos (Sum.inl x)) 0) (splitL h s) *
      ENNReal.ofReal (Real.exp (ν * pdist (pos (Sum.inl x)) (pos (Sum.inl y)))) *
        ENNReal.ofReal (Real.exp (ν * dlt pos y (splitR h s))) := by
  unfold wt
  rw [← ofReal_exp_add_nat, ← ofReal_exp_add_nat]
  refine ofReal_exp_le hν ?_
  have h1 := rad_split pos h s
  have h2 := rad_le_dlt pos x y (splitR h s)
  have h3 := le_max_left (pdist (pos (Sum.inl x)) 0) (rad pos (splitL h s))
  have h4 := le_max_right (pdist (pos (Sum.inl x)) 0) (rad pos (splitL h s))
  have h5 := le_max_left (rad pos (splitL h s)) (rad pos (splitR h s))
  have h6 := le_max_right (rad pos (splitL h s)) (rad pos (splitR h s))
  have h7 : max 0 (rad pos s) = rad pos s := max_eq_right (Nat.zero_le _)
  rw [h7]
  rcases le_total (rad pos (splitL h s)) (rad pos (splitR h s)) with h8 | h8
  · rw [max_eq_right h8] at h1; omega
  · rw [max_eq_left h8] at h1; omega

theorem AN_etr_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (ρ : ℕ) (G : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞}
    (hG : ∀ x y, G x y ≤ g) {d : ℕ} (Φ : EK (Fi ⊕ Co) N (d + 2)) :
    AN pos ν ρ (etr G Φ) ≤ g * AN pos ν ρ Φ := by
  unfold AN etr
  calc ∑' s, wt pos ν ρ s * ∑' t : Fi × Fi × LieIdx N, G t.1 t.2.1 * Φ (traceArg t s)
      ≤ ∑' s, ∑' t : Fi × Fi × LieIdx N, g * (wt pos ν ρ (traceArg t s) * Φ (traceArg t s)) := by
        refine ENNReal.tsum_le_tsum fun s => ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun t => ?_
        calc wt pos ν ρ s * (G t.1 t.2.1 * Φ (traceArg t s))
            = G t.1 t.2.1 * (wt pos ν ρ s * Φ (traceArg t s)) := by ring
          _ ≤ g * (wt pos ν ρ (traceArg t s) * Φ (traceArg t s)) :=
            mul_le_mul' (hG _ _) (mul_le_mul_left (wt_le_of pos pos hν s _
              (max_le_max le_rfl (rad_traceArg pos t s))) _)
    _ = ∑' t : Fi × Fi × LieIdx N, ∑' s, g * (wt pos ν ρ (traceArg t s) * Φ (traceArg t s)) :=
        ENNReal.tsum_comm
    _ = ∑' p : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N),
          g * (wt pos ν ρ (traceArg p.1 p.2) * Φ (traceArg p.1 p.2)) :=
        (ENNReal.tsum_prod (f := fun t s => g * (wt pos ν ρ (traceArg t s) * Φ (traceArg t s)))).symm
    _ = g * ∑' p : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N),
          wt pos ν ρ (traceArg p.1 p.2) * Φ (traceArg p.1 p.2) := ENNReal.tsum_mul_left
    _ ≤ g * ∑' u, wt pos ν ρ u * Φ u :=
        mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective YMFlow.Lib.Misc.traceArg_injective
          (fun u => wt pos ν ρ u * Φ u)) _

theorem AN_iterate_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (ρ : ℕ) (G : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞}
    (hG : ∀ x y, G x y ≤ g) (D : ℕ) (Φ : EF Fi Co N) (hΦ : Φ.DegLE D) :
    ∀ k d, AN pos ν ρ (((elapF G)^[k] Φ) d) ≤ ((D : ℝ≥0∞) ^ 2 * g) ^ k * AN pos ν ρ (Φ (d + 2 * k)) := by
  intro k
  induction k with
  | zero => intro d; simp
  | succ k ih =>
    intro d
    rw [Function.iterate_succ_apply']
    by_cases h0 : Φ (d + 2 + 2 * k) = 0
    · rw [elapF_zero_of G _ d (iterate_elapF_zero_of G Φ k (d + 2) h0), AN_zero]
      exact zero_le
    by_cases hD : d + 2 + 2 * k ≤ D
    · have e1 : AN pos ν ρ (elapF G ((elapF G)^[k] Φ) d) ≤
          ENNReal.ofReal (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) *
            (g * AN pos ν ρ (((elapF G)^[k] Φ) (d + 2))) := by
        unfold elapF
        rw [AN_const_mul]
        exact mul_le_mul_right ((AN_etr_le pos hν ρ G hG _).trans
          (mul_le_mul_right (AN_esym_le pos ν ρ _) _)) _
      refine e1.trans ?_
      calc ENNReal.ofReal (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) * (g * AN pos ν ρ (((elapF G)^[k] Φ) (d + 2)))
          ≤ (D : ℝ≥0∞) ^ 2 * (g * (((D : ℝ≥0∞) ^ 2 * g) ^ k * AN pos ν ρ (Φ (d + 2 + 2 * k)))) :=
            mul_le_mul' (lapc_le (by omega)) (mul_le_mul_right (ih (d + 2)) _)
        _ = ((D : ℝ≥0∞) ^ 2 * g) ^ (k + 1) * AN pos ν ρ (Φ (d + 2 * (k + 1))) := by
            rw [show d + 2 * (k + 1) = d + 2 + 2 * k by ring, pow_succ]; ring
    · exact absurd (hΦ _ (by omega)) h0

theorem AN_eheat_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (ρ : ℕ) (G : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞}
    (hG : ∀ x y, G x y ≤ g) (D : ℕ) (Φ : EF Fi Co N) (hΦ : Φ.DegLE D) (d : ℕ) :
    AN pos ν ρ (eheat G Φ d) ≤
      ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k * AN pos ν ρ (Φ (d + 2 * k)) := by
  have hS := (YMFlow.Lib.Majorant.esym_degLE (Φ := Φ) (D := D) hΦ)
  have e1 : AN pos ν ρ (eheat G Φ d) = ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
      AN pos ν ρ (((elapF G)^[k] (fun d => esym (Φ d))) d) := by
    unfold AN eheat
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun k => tsum_congr fun s => by ring
  rw [e1, tsum_eq_sum (s := Finset.range (D + 1))]
  · refine Finset.sum_le_sum fun k _ => ?_
    calc (k.factorial : ℝ≥0∞)⁻¹ * AN pos ν ρ (((elapF G)^[k] (fun d => esym (Φ d))) d)
        ≤ 1 * (((D : ℝ≥0∞) ^ 2 * g) ^ k * AN pos ν ρ (esym (Φ (d + 2 * k)))) :=
          mul_le_mul' (ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero))
            (AN_iterate_le pos hν ρ G hG D _ hS k d)
      _ ≤ ((D : ℝ≥0∞) ^ 2 * g) ^ k * AN pos ν ρ (Φ (d + 2 * k)) := by
          rw [one_mul]; exact mul_le_mul_right (AN_esym_le pos ν ρ _) _
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [iterate_elapF_zero_of G _ k d (hS _ (by omega)), AN_zero, mul_zero]

theorem FN_eheat_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (G : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞}
    (hG : ∀ x y, G x y ≤ g) (D : ℕ) (Φ : EF Fi Co N) (hΦ : Φ.DegLE D) :
    FN pos ν (eheat G Φ) ≤ heatC D g * FN pos ν Φ := by
  unfold FN heatC
  calc ∑' d, AN pos ν 0 (eheat G Φ d)
      ≤ ∑' d, ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k * AN pos ν 0 (Φ (d + 2 * k)) :=
        ENNReal.tsum_le_tsum fun d => AN_eheat_le pos hν 0 G hG D Φ hΦ d
    _ = ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k * ∑' d, AN pos ν 0 (Φ (d + 2 * k)) := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left
    _ ≤ ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k * ∑' d, AN pos ν 0 (Φ d) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
          (fun a b h => by simpa using h) (fun d => AN pos ν 0 (Φ d))) _
    _ = _ := by rw [Finset.sum_mul]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Fi Co : Type}

theorem TS_iter_ne_top (pos : Fi ⊕ Co → Pt ℤ) (G : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞} (hg : ∀ x y, G x y ≤ g)
    (hg' : g ≠ ⊤) {Φ : EF Fi Co N} {D : ℕ} (hΦ : Φ.DegLE D) (hF : FN pos 0 Φ ≠ ⊤) (k d : ℕ) :
    TS (((elapF G)^[k] (fun d => esym (Φ d))) d) ≠ ⊤ := by
  rw [← AN_zero_rate pos 0]
  refine ne_top_of_le_ne_top ?_ (AN_iterate_le pos le_rfl 0 G hg D _ (esym_degLE hΦ) k d)
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) hg')) ?_
  rw [AN_zero_rate]
  exact ne_top_of_le_ne_top hF ((TS_esym_le _).trans (TS_le_FN pos Φ _))

theorem traceArg_inj {d : ℕ} (s : Fin d → MSlot Fi Co N) :
    Injective fun t : Fi × Fi × LieIdx N => traceArg t s := fun t t' h =>
  congrArg Prod.fst (YMFlow.Lib.Misc.traceArg_injective (a₁ := (t, s)) (a₂ := (t', s)) h)

theorem heatSumm_of (pos : Fi ⊕ Co → Pt ℤ) (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞)
    (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) {g : ℝ≥0∞} (hg : ∀ x y, G x y ≤ g) (hg' : g ≠ ⊤) (P : MFam Fi Co N)
    (Φ : EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hF : FN pos 0 Φ ≠ ⊤) :
    YMFlow.M2.HeatSumm Γ P := by
  intro k d s
  have hk := iterate_lapF_le Γ G hG _ _ (fun d s => msym_le (P d) (Φ d) (h d) s) k
  refine summable_abs_of_enorm _
    (fun t => g * esym (((elapF G)^[k] (fun d => esym (Φ d))) (d + 2)) (traceArg t s))
    (fun t => enorm_mul_le_of ((hG _ _).trans (hg _ _)) (msym_le _ _ (hk (d + 2)) _)) ?_
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top hg' (ne_top_of_le_ne_top ?_ (ENNReal.tsum_comp_le_tsum_of_injective
    (traceArg_inj s) _))
  exact ne_top_of_le_ne_top (TS_iter_ne_top pos G hg hg' hΦ hF k (d + 2)) (TS_esym_le _)

theorem TS_eheat_ne_top (pos : Fi ⊕ Co → Pt ℤ) (G : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞} (hg : ∀ x y, G x y ≤ g)
    (hg' : g ≠ ⊤) {Φ : EF Fi Co N} {D : ℕ} (hΦ : Φ.DegLE D) (hF : FN pos 0 Φ ≠ ⊤) (d : ℕ) :
    TS (eheat G Φ d) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (heatC_ne_top D hg') hF)
    ((TS_le_FN pos (eheat G Φ) d).trans (FN_eheat_le pos le_rfl G hg D Φ hΦ))

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

theorem trace_summable (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) {g : ℝ≥0∞}
    (hg : ∀ x y, G x y ≤ g) (hg' : g ≠ ⊤) {d : ℕ} (F : MKern Fi Co N (d + 2)) (Φ : EK (Fi ⊕ Co) N (d + 2))
    (h : ∀ s, ‖F s‖ₑ ≤ Φ s) (hT : TS Φ ≠ ⊤) (s : Fin d → MSlot Fi Co N) :
    Summable fun t : Fi × Fi × LieIdx N => Γ t.1 t.2.1 * F (traceArg t s) := by
  refine (summable_abs_of_enorm _ (fun t => g * Φ (traceArg t s))
    (fun t => enorm_mul_le_of ((hG _ _).trans (hg _ _)) (h _)) ?_).of_abs
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hg' (ne_top_of_le_ne_top hT
    (ENNReal.tsum_comp_le_tsum_of_injective (traceArg_inj s) _))

theorem lapF_add (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) {g : ℝ≥0∞}
    (hg : ∀ x y, G x y ≤ g) (hg' : g ≠ ⊤) (A B : MFam Fi Co N) (ΦA ΦB : EF Fi Co N)
    (hA : ∀ d s, ‖A d s‖ₑ ≤ ΦA d s) (hB : ∀ d s, ‖B d s‖ₑ ≤ ΦB d s) (hTA : ∀ d, TS (ΦA d) ≠ ⊤)
    (hTB : ∀ d, TS (ΦB d) ≠ ⊤) : MFam.lapF Γ (A + B) = MFam.lapF Γ A + MFam.lapF Γ B := by
  funext d s
  have h1 := trace_summable Γ G hG hg hg' _ _ (msym_le _ _ (hA (d + 2))) (ne_top_of_le_ne_top (hTA _)
    (TS_esym_le _)) s
  have h2 := trace_summable Γ G hG hg hg' _ _ (msym_le _ _ (hB (d + 2))) (ne_top_of_le_ne_top (hTB _)
    (TS_esym_le _)) s
  simp only [MFam.lapF, MKern.lap, MKern.trace, Pi.add_apply, sym_add]
  rw [← mul_add, ← Summable.tsum_add h1 h2]
  exact congrArg _ (tsum_congr fun t => mul_add _ _ _)

theorem iter_lapF_add (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) {g : ℝ≥0∞}
    (hg : ∀ x y, G x y ≤ g) (hg' : g ≠ ⊤) (A B : MFam Fi Co N) (ΦA ΦB : EF Fi Co N)
    (hA : ∀ d s, ‖A d s‖ₑ ≤ ΦA d s) (hB : ∀ d s, ‖B d s‖ₑ ≤ ΦB d s)
    (hTA : ∀ k d, TS (((elapF G)^[k] ΦA) d) ≠ ⊤) (hTB : ∀ k d, TS (((elapF G)^[k] ΦB) d) ≠ ⊤) :
    ∀ k, (MFam.lapF Γ)^[k] (A + B) = (MFam.lapF Γ)^[k] A + (MFam.lapF Γ)^[k] B
  | 0 => rfl
  | k + 1 => by
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply',
      iter_lapF_add Γ G hG hg hg' A B ΦA ΦB hA hB hTA hTB k]
    exact lapF_add Γ G hG hg hg' _ _ _ _ (iterate_lapF_le Γ G hG A ΦA hA k)
      (iterate_lapF_le Γ G hG B ΦB hB k) (hTA k) (hTB k)

theorem heat_add (pos : Fi ⊕ Co → Pt ℤ) (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y)
    {g : ℝ≥0∞} (hg : ∀ x y, G x y ≤ g) (hg' : g ≠ ⊤) (P Q : MFam Fi Co N) (Φ Ψ : EF Fi Co N)
    (hP : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (hQ : ∀ d s, ‖Q d s‖ₑ ≤ Ψ d s) {D : ℕ} (hΦ : Φ.DegLE D) (hΨ : Ψ.DegLE D)
    (hFΦ : FN pos 0 Φ ≠ ⊤) (hFΨ : FN pos 0 Ψ ≠ ⊤) (t : ℝ) :
    MFam.heat Γ t (P + Q) = MFam.heat Γ t P + MFam.heat Γ t Q := by
  funext d s
  rw [Pi.add_apply, Pi.add_apply, heat_eq_sum Γ G hG _ _ (majorant_add hP hQ) (degLE_add hΦ hΨ),
    heat_eq_sum Γ G hG P Φ hP hΦ, heat_eq_sum Γ G hG Q Ψ hQ hΨ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [symF_add, iter_lapF_add Γ G hG hg hg' P.symF Q.symF (fun d => esym (Φ d)) (fun d => esym (Ψ d))
    (fun d s => msym_le _ _ (hP d) s) (fun d s => msym_le _ _ (hQ d) s)
    (TS_iter_ne_top pos G hg hg' hΦ hFΦ) (TS_iter_ne_top pos G hg hg' hΨ hFΨ) k, Pi.add_apply, Pi.add_apply,
    mul_add]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem coef_le_toForm {m : ℕ} (F : CKern (Link ℤ) N m) (es : Fin m → Link ℤ) (α : Fin m → LieIdx N) :
    ‖F (fun i => (es i, α i))‖ₑ ≤ ‖CKern.toForm F es‖ₑ := by
  have h := (CKern.toForm F es).le_opNorm (fun i => lieBasis N (α i))
  simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] at h
  rw [YMFlow.Lib.Misc.toForm_basis] at h
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem AN_toFine_le_wnorm (b : ℕ) {ν : ℝ} (f : ZPoly N) (d : ℕ) :
    AN (YMFlow.M2.posZ b) ν 0 (fun s => ‖ZPoly.toFine b f d s‖ₑ) ≤
      (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * ∑' es : Fin d → Link ℤ,
        ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖CKern.toForm (f d) es‖₊ : ℝ≥0∞) := by
  refine (AN_toFine_le b f d).trans ?_
  rw [tsum_split_colours, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [tsum_fintype]
  have h : ∀ α : Fin d → LieIdx N, ‖f d (fun i => (es i, α i))‖ₑ ≤ (‖CKern.toForm (f d) es‖₊ : ℝ≥0∞) :=
    fun α => coef_le_toForm (f d) es α
  calc ∑ α : Fin d → LieIdx N, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * ‖f d (fun i => (es i, α i))‖ₑ
      ≤ ∑ _α : Fin d → LieIdx N, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
          (‖CKern.toForm (f d) es‖₊ : ℝ≥0∞) := Finset.sum_le_sum fun α _ => mul_le_mul_right (h α) _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem FN_toFine_le (b : ℕ) {ν : ℝ} (f : ZPoly N) (D : ℕ) (hf : f.DegLE D) :
    FN (YMFlow.M2.posZ b) ν (fun d s => ‖ZPoly.toFine b f d s‖ₑ) ≤
      ((Fintype.card (LieIdx N) : ℝ≥0∞) + 1) ^ D * ZPoly.wnorm ν f := by
  unfold FN ZPoly.wnorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  by_cases hd : d ≤ D
  · refine (AN_toFine_le_wnorm b f d).trans (mul_le_mul_left ?_ _)
    exact (pow_le_pow_left₀ (zero_le) le_self_add d).trans (pow_le_pow_right₀ le_add_self hd)
  · have h0 : f d = 0 := hf d (by omega)
    refine le_of_eq_of_le ?_ (zero_le)
    simp [AN, ZPoly.toFine, fineSlots, h0]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem input_FN (b : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (f : ZPoly N) {d : ℕ} (hf : f.DegLE d)
    (hfin : ZPoly.wnorm ν f ≠ ⊤) : FN (YMFlow.M2.posZ b) 0 (fun d s => ‖ZPoly.toFine b f d s‖ₑ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (FN_toFine_le b f d hf)
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,
    ENNReal.one_ne_top⟩)) (ne_top_of_le_ne_top hfin (wnorm_mono hν f))

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem toForm_le_sum {m : ℕ} (F : CKern (Link ℤ) N m) (es : Fin m → Link ℤ) :
    (‖CKern.toForm F es‖₊ : ℝ≥0∞) ≤ ∑ α : Fin m → LieIdx N, ‖F (fun i => (es i, α i))‖ₑ := by
  have h := YMFlow.Lib.Misc.norm_toForm_le F es
  change ‖CKern.toForm F es‖ₑ ≤ _
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact Finset.sum_congr rfl fun α _ => (Real.enorm_eq_ofReal_abs _).symm

theorem wnorm_le_FN {b : ℕ} (hb : b ≠ 0) {ν : ℝ} (hν : 0 ≤ ν) (P : ZPoly N) :
    ZPoly.wnorm ν P ≤ FN (YMFlow.M2.posZ b ∘ Sum.inr) ν (fun d s => ‖P d s‖ₑ) := by
  unfold ZPoly.wnorm FN AN
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [tsum_split_colours]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [tsum_fintype]
  refine le_trans (mul_le_mul_right (toForm_le_sum (P d) es) _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => mul_le_mul_left ?_ _
  unfold wt
  refine ofReal_exp_le hν ?_
  refine le_trans ?_ (le_max_right _ _)
  refine Finset.sup_le fun i _ => ?_
  refine le_trans (pdist_coarseZ_ge hb (es i).1) ?_
  exact Finset.le_sup (f := fun i => pdist ((YMFlow.M2.posZ b ∘ Sum.inr) ((fun i => (es i, α i)) i).1) 0)
    (Finset.mem_univ i)

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

theorem AN_esubst_le (pos : Fi ⊕ Co → Pt ℤ) {X : Type} (posX : X → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (ρ : ℕ)
    (S : Fi ⊕ Co → X → ℝ≥0∞) {M : ℝ≥0∞}
    (hS : ∀ u, ∑' v, ENNReal.ofReal (Real.exp (ν * pdist (pos u) (posX v))) * S u v ≤ M) {d : ℕ}
    (Φ : EK (Fi ⊕ Co) N d) : AN posX ν ρ (esubst S Φ) ≤ M ^ d * AN pos ν ρ Φ := by
  set w : Fi ⊕ Co → X → ℝ≥0∞ := fun u v => ENNReal.ofReal (Real.exp (ν * pdist (pos u) (posX v))) * S u v
  have hw : ∀ (e : Fin d → Fi ⊕ Co) (α : Fin d → LieIdx N),
      ∑' v : Fin d → X, wt posX ν ρ (fun i => (v i, α i)) * ∏ i, S (e i) (v i) ≤
        wt pos ν ρ (fun i => (e i, α i)) * M ^ d := by
    intro e α
    calc ∑' v : Fin d → X, wt posX ν ρ (fun i => (v i, α i)) * ∏ i, S (e i) (v i)
        ≤ ∑' v : Fin d → X, wt pos ν ρ (fun i => (e i, α i)) * ∏ i, w (e i) (v i) := by
          refine ENNReal.tsum_le_tsum fun v => ?_
          have h1 : wt posX ν ρ (fun i => (v i, α i)) ≤ wt pos ν ρ (fun i => (e i, α i)) *
              ∏ i, ENNReal.ofReal (Real.exp (ν * pdist (pos (e i)) (posX (v i)))) := by
            unfold wt
            rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hν))
            exact_mod_cast rad_subst_le pos posX e v α ρ
          calc wt posX ν ρ (fun i => (v i, α i)) * ∏ i, S (e i) (v i)
              ≤ wt pos ν ρ (fun i => (e i, α i)) *
                  (∏ i, ENNReal.ofReal (Real.exp (ν * pdist (pos (e i)) (posX (v i))))) *
                  ∏ i, S (e i) (v i) := mul_le_mul_left h1 _
            _ = _ := by rw [mul_assoc, ← Finset.prod_mul_distrib]
      _ = wt pos ν ρ (fun i => (e i, α i)) * ∏ i, ∑' c, w (e i) c := by
          rw [ENNReal.tsum_mul_left, YMFlow.Lib.Series.tsum_pi_prod d (fun i c => w (e i) c)]
      _ ≤ wt pos ν ρ (fun i => (e i, α i)) * M ^ d := by
          refine mul_le_mul_right ?_ _
          calc ∏ i, ∑' c, w (e i) c ≤ ∏ _i : Fin d, M := Finset.prod_le_prod' fun i _ => hS (e i)
            _ = M ^ d := by simp
  unfold AN esubst
  calc ∑' s, wt posX ν ρ s * ∑' e : Fin d → Fi ⊕ Co, (∏ i, S (e i) (s i).1) * Φ (fun i => (e i, (s i).2))
      = ∑' α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co, Φ (fun i => (e i, α i)) *
          ∑' v : Fin d → X, wt posX ν ρ (fun i => (v i, α i)) * ∏ i, S (e i) (v i) := by
        rw [tsum_split_colours, ENNReal.tsum_comm]
        refine tsum_congr fun α => ?_
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun e => tsum_congr fun v => by ring
    _ ≤ ∑' α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co, Φ (fun i => (e i, α i)) *
          (wt pos ν ρ (fun i => (e i, α i)) * M ^ d) :=
        ENNReal.tsum_le_tsum fun α => ENNReal.tsum_le_tsum fun e => mul_le_mul_right (hw e α) _
    _ = M ^ d * ∑' s, wt pos ν ρ s * Φ s := by
        rw [tsum_split_colours (fun s => wt pos ν ρ s * Φ s), ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun α => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun e => by ring

theorem BN_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (G : Fi → Fi → ℝ≥0∞) {g : ℝ≥0∞}
    (hG : ∀ x y, G x y ≤ g) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) {M : ℝ≥0∞} (hS : RowBound pos pos ν S M)
    (D : ℕ) (Φ : EF Fi Co N) (hΦ : Φ.DegLE D) (a : ℕ) :
    ∑' q : Fi × LieIdx N, AN pos ν (pdist (pos (Sum.inl q.1)) 0) (ebracket G S Φ q.1 q.2 a) ≤
      M ^ a * (heatC D g * ((D : ℝ≥0∞) * FN pos ν Φ)) := by
  unfold ebracket heatC
  calc ∑' q : Fi × LieIdx N, AN pos ν (pdist (pos (Sum.inl q.1)) 0) (esubst S (eheat G (edfine Φ q.1 q.2) a))
      ≤ ∑' q : Fi × LieIdx N, M ^ a * ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k *
          AN pos ν (pdist (pos (Sum.inl q.1)) 0) (edfine Φ q.1 q.2 (a + 2 * k)) :=
        ENNReal.tsum_le_tsum fun q => (AN_esubst_le pos pos hν _ S hS _).trans
          (mul_le_mul_right (AN_eheat_le pos hν _ G hG D _ (edfine_deg Φ D hΦ q.1 q.2) a) _)
    _ = M ^ a * ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k *
          ∑' q : Fi × LieIdx N, AN pos ν (pdist (pos (Sum.inl q.1)) 0) (edfine Φ q.1 q.2 (a + 2 * k)) := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 1
        exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left
    _ ≤ M ^ a * ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k * ((D : ℝ≥0∞) * FN pos ν Φ) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun k _ => mul_le_mul_right ?_ _) _
        refine (AN_edfine_le pos ν Φ (a + 2 * k)).trans ?_
        have h := natmul_AN_le_FN pos ν D Φ hΦ (a + 2 * k + 1)
        push_cast at h ⊢
        exact h
    _ = M ^ a * (∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k * ((D : ℝ≥0∞) * FN pos ν Φ)) := rfl
    _ = _ := by rw [Finset.sum_mul]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem rowG {b : ℕ} {c C ν : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hν : ν ≤ c / 2) :
    RowBound (YMFlow.M2.posZ b ∘ Sum.inl) (YMFlow.M2.posZ b ∘ Sum.inl) ν (Gm b c C) (mGc c C) := by
  intro x
  calc ∑' y : FineZ b, ENNReal.ofReal (Real.exp (ν * pdist ((YMFlow.M2.posZ b ∘ Sum.inl) x) ((YMFlow.M2.posZ b ∘ Sum.inl) y))) *
        Gm b c C x y
      ≤ ∑' y : FineZ b, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * pdist x.1.1 y.1.1))) :=
        ENNReal.tsum_le_tsum fun y => term_le hC hν _
    _ ≤ ∑' e : Link ℤ, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * pdist x.1.1 e.1))) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun e : Link ℤ => ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * pdist x.1.1 e.1))))
    _ = mGc c C := by rw [ENNReal.tsum_mul_left, YMFlow.Lib.Series.tsum_ofReal_exp_link (by linarith)]; rfl

theorem rowJ {b : ℕ} (hb : b ≠ 0) {c C ν : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hν : ν ≤ c / 2) (x : FineZ b) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (ν * pdist x.1.1 (coarseZ b f.1))) * Jm b c C x f ≤ mGc c C := by
  have hinj : Injective fun f : Link ℤ => ((coarseZ b f.1, f.2) : Link ℤ) := by
    intro f f' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (YMFlow.Lib.Misc.coarseZ_injective hb h.1) h.2
  calc ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (ν * pdist x.1.1 (coarseZ b f.1))) * Jm b c C x f
      ≤ ∑' f : Link ℤ, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * pdist x.1.1 (coarseZ b f.1)))) :=
        ENNReal.tsum_le_tsum fun f => term_le hC hν _
    _ ≤ ∑' e : Link ℤ, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * pdist x.1.1 e.1))) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun e : Link ℤ => ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * pdist x.1.1 e.1))))
    _ = mGc c C := by rw [ENNReal.tsum_mul_left, YMFlow.Lib.Series.tsum_ofReal_exp_link (by linarith)]; rfl

theorem rowS {b : ℕ} (hb : b ≠ 0) {c C ν : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hν : ν ≤ c / 2) :
    RowBound (YMFlow.M2.posZ b) (YMFlow.M2.posZ b) ν (Sm b c C) (1 + mGc c C) := by
  intro u
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  rcases u with x | f
  · simp only [Sm]
    refine add_le_add (le_of_eq ?_) (rowJ hb hc hC hν x)
    exact tsum_ite_eq_one x _ (ofReal_exp_self ν _)
  · simp only [Sm, mul_zero, tsum_zero, zero_add]
    exact (le_of_eq (tsum_ite_eq_one f _ (ofReal_exp_self ν _))).trans le_self_add

theorem rowSJ {b : ℕ} (hb : b ≠ 0) {c C ν : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hν : ν ≤ c / 2) :
    RowBound (YMFlow.M2.posZ b) (YMFlow.M2.posZ b ∘ Sum.inr) ν (SJm b c C) (1 + mGc c C) := by
  intro u
  rcases u with x | f
  · exact (rowJ hb hc hC hν x).trans le_add_self
  · exact (le_of_eq (tsum_ite_eq_one f _ (ofReal_exp_self ν _))).trans le_self_add

end YMFlow.Lib.Majorant
