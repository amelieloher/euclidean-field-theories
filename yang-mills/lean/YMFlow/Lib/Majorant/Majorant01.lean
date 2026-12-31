module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# YMFlow.Lib.Majorant.Majorant01

Library subject `Majorant`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.FormalZ.Maj`
- `YMFlow.M2.Proofs.FormalZ.Norm1`
- `YMFlow.M2.Proofs.FormalZ.Norm2`
- `YMFlow.M2.Proofs.FormalZ.Norm3`
- `YMFlow.M2.Proofs.FormalZ.Norm4`
- `YMFlow.M2.Proofs.FormalZ.Lattice`
- `YMFlow.M2.Proofs.FormalZ.Conv`
- `YMFlow.M2.Proofs.FormalZ.Conv2`
- `YMFlow.M2.Proofs.FormalZ.Bound`
- `YMFlow.M2.Proofs.FormalZ.Fin1`
- `YMFlow.M2.Proofs.FormalZ.Fin2`
- `YMFlow.M2.Proofs.FormalZ.Fin3`
- `YMFlow.M2.Proofs.FormalZ.Lin1`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

/-- A nonnegative kernel of degree `d` on slots of type `X`. -/
abbrev EK (X : Type) (N d : ℕ) : Type := (Fin d → X × LieIdx N) → ℝ≥0∞

/-- A nonnegative family of kernels on the mixed slots. -/
abbrev EF (Fi Co : Type) (N : ℕ) : Type := (d : ℕ) → EK (Fi ⊕ Co) N d

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant.EF

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

/-- The family has degree at most `D`. -/
def DegLE (P : EF Fi Co N) (D : ℕ) : Prop := ∀ d, D < d → P d = 0

end YMFlow.Lib.Majorant.EF

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

/-- `Sym` on nonnegative kernels. -/
def esym {X : Type} {d : ℕ} (Φ : EK X N d) : EK X N d := fun s =>
  (d.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin d), Φ (s ∘ σ)

/-- The trace with a nonnegative covariance. -/
def etr (G : Fi → Fi → ℝ≥0∞) {d : ℕ} (Φ : EK (Fi ⊕ Co) N (d + 2)) : EK (Fi ⊕ Co) N d := fun s =>
  ∑' t : Fi × Fi × LieIdx N, G t.1 t.2.1 * Φ (traceArg t s)

/-- `𝓛` on nonnegative families. -/
def elapF (G : Fi → Fi → ℝ≥0∞) (P : EF Fi Co N) : EF Fi Co N := fun d s =>
  ENNReal.ofReal (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) * etr G (esym (P (d + 2))) s

/-- The heat semigroup at times `|t| ≤ 1`, majorised. -/
def eheat (G : Fi → Fi → ℝ≥0∞) (P : EF Fi Co N) : EF Fi Co N := fun d s =>
  ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * ((elapF G)^[k] (fun d => esym (P d))) d s

/-- The derivative in a fine slot. -/
def edfine (P : EF Fi Co N) (x : Fi) (α : LieIdx N) : EF Fi Co N := fun d s =>
  ((d : ℝ≥0∞) + 1) * esym (P (d + 1)) (Fin.cons (Sum.inl x, α) s)

/-- A substitution of the slots with a nonnegative slot kernel. -/
def esubst {X : Type} (S : Fi ⊕ Co → X → ℝ≥0∞) {d : ℕ} (Φ : EK (Fi ⊕ Co) N d) : EK X N d := fun s =>
  ∑' e : Fin d → Fi ⊕ Co, (∏ i, S (e i) (s i).1) * Φ (fun i => (e i, (s i).2))

/-- `f_{[x]}` majorised. -/
def ebracket (G : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (P : EF Fi Co N) (x : Fi) (α : LieIdx N) :
    EF Fi Co N := fun d => esubst S (eheat G (edfine P x α) d)

theorem esym_zero {X : Type} {d : ℕ} : esym (0 : EK X N d) = 0 := by
  funext s; simp [esym]

theorem elapF_zero_of (G : Fi → Fi → ℝ≥0∞) (P : EF Fi Co N) (d : ℕ) (h : P (d + 2) = 0) : elapF G P d = 0 := by
  funext s; simp [elapF, etr, h, esym_zero]

theorem iterate_elapF_zero_of (G : Fi → Fi → ℝ≥0∞) (P : EF Fi Co N) :
    ∀ k d, P (d + 2 * k) = 0 → ((elapF G)^[k] P) d = 0
  | 0, d, h => by simpa using h
  | k + 1, d, h => by
    rw [Function.iterate_succ_apply']
    exact elapF_zero_of G _ d (iterate_elapF_zero_of G P k (d + 2) (by rw [show d + 2 + 2 * k = d + 2 * (k + 1) by ring]; exact h))

theorem eheat_zero_of (G : Fi → Fi → ℝ≥0∞) (P : EF Fi Co N) (d : ℕ) (hP : ∀ e, d ≤ e → P e = 0) :
    eheat G P d = 0 := by
  funext s
  have h : ∀ k, ((elapF G)^[k] (fun d => esym (P d))) d = 0 := fun k =>
    iterate_elapF_zero_of G _ k d (by simp [hP (d + 2 * k) (by omega), esym_zero])
  simp [eheat, h]

theorem edfine_zero_of (P : EF Fi Co N) (x : Fi) (α : LieIdx N) (d : ℕ) (h : P (d + 1) = 0) :
    edfine P x α d = 0 := by
  funext s; simp [edfine, h, esym_zero]

theorem esubst_zero {X : Type} (S : Fi ⊕ Co → X → ℝ≥0∞) {d : ℕ} : esubst S (0 : EK (Fi ⊕ Co) N d) = 0 := by
  funext s; simp [esubst]

theorem enorm_le_iff_norm_le_toReal {E : Type} [NormedAddCommGroup E] {x : E} {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ‖x‖ₑ ≤ M ↔ ‖x‖ ≤ M.toReal := by
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hM]

theorem enorm_mul_le_of {a b : ℝ} {A B : ℝ≥0∞} (ha : ‖a‖ₑ ≤ A) (hb : ‖b‖ₑ ≤ B) : ‖a * b‖ₑ ≤ A * B := by
  rw [enorm_mul]; exact mul_le_mul' ha hb

theorem enorm_prod_le_of {ι : Type} (s : Finset ι) {a : ι → ℝ} {A : ι → ℝ≥0∞} (h : ∀ i, ‖a i‖ₑ ≤ A i) :
    ‖∏ i ∈ s, a i‖ₑ ≤ ∏ i ∈ s, A i := by
  rw [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
  exact Finset.prod_le_prod' fun i _ => h i

theorem enorm_tsum_le_of {ι : Type} {a : ι → ℝ} {A : ι → ℝ≥0∞} (h : ∀ i, ‖a i‖ₑ ≤ A i) :
    ‖∑' i, a i‖ₑ ≤ ∑' i, A i :=
  enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum h)

theorem enorm_sum_le_of {ι : Type} (s : Finset ι) {a : ι → ℝ} {A : ι → ℝ≥0∞} (h : ∀ i, ‖a i‖ₑ ≤ A i) :
    ‖∑ i ∈ s, a i‖ₑ ≤ ∑ i ∈ s, A i :=
  (enorm_sum_le s a).trans (Finset.sum_le_sum fun i _ => h i)

theorem enorm_natCast_inv (n : ℕ) : ‖((n : ℝ))⁻¹‖ₑ ≤ ((n : ℝ≥0∞))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [enorm_inv (by positivity), Real.enorm_natCast]

theorem sym_le {X : Type} {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) (Φ : EK X N d) (h : ∀ s, ‖F s‖ₑ ≤ Φ s)
    (s : Fin d → X × LieIdx N) : ‖(d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), F (s ∘ σ)‖ₑ ≤ esym Φ s := by
  refine enorm_mul_le_of (enorm_natCast_inv _) (enorm_sum_le_of _ fun σ => h _)

theorem msym_le {d : ℕ} (F : MKern Fi Co N d) (Φ : EK (Fi ⊕ Co) N d) (h : ∀ s, ‖F s‖ₑ ≤ Φ s)
    (s : Fin d → MSlot Fi Co N) : ‖MKern.sym F s‖ₑ ≤ esym Φ s := sym_le F Φ h s

theorem trace_le (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) {d : ℕ}
    (F : MKern Fi Co N (d + 2)) (Φ : EK (Fi ⊕ Co) N (d + 2)) (h : ∀ s, ‖F s‖ₑ ≤ Φ s) (s : Fin d → MSlot Fi Co N) :
    ‖MKern.trace Γ F s‖ₑ ≤ etr G Φ s :=
  enorm_tsum_le_of fun _ => enorm_mul_le_of (hG _ _) (h _)

theorem lapF_le (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) (P : MFam Fi Co N)
    (Φ : EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    ‖MFam.lapF Γ P d s‖ₑ ≤ elapF G Φ d s := by
  refine enorm_mul_le_of (le_of_eq ?_) (trace_le Γ G hG _ _ (msym_le _ _ (h _)) s)
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]

theorem iterate_lapF_le (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y)
    (P : MFam Fi Co N) (Φ : EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) :
    ∀ k d s, ‖((MFam.lapF Γ)^[k] P) d s‖ₑ ≤ ((elapF G)^[k] Φ) d s
  | 0, d, s => h d s
  | k + 1, d, s => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lapF_le Γ G hG _ _ (iterate_lapF_le Γ G hG P Φ h k) d s

theorem heat_le (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) {t : ℝ} (ht : |t| ≤ 1)
    (P : MFam Fi Co N) (Φ : EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    ‖MFam.heat Γ t P d s‖ₑ ≤ eheat G Φ d s := by
  refine enorm_tsum_le_of fun k => enorm_mul_le_of ?_
    (iterate_lapF_le Γ G hG _ _ (fun d s => msym_le _ _ (h d) s) k d s)
  rw [div_eq_mul_inv]
  refine (enorm_mul_le_of (b := ((k.factorial : ℕ) : ℝ)⁻¹) (B := (k.factorial : ℝ≥0∞)⁻¹) (A := 1) ?_
    (enorm_natCast_inv _)).trans (le_of_eq (one_mul _))
  rw [enorm_pow, Real.enorm_eq_ofReal_abs]
  exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 ht)

theorem dfine_le (P : MFam Fi Co N) (Φ : EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (x : Fi) (α : LieIdx N)
    (d : ℕ) (s : Fin d → MSlot Fi Co N) : ‖MFam.dfine P x α d s‖ₑ ≤ edfine Φ x α d s := by
  refine enorm_mul_le_of (le_of_eq ?_) (msym_le _ _ (h _) _)
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
  simp

theorem subst_le {X : Type} (σ : Fi ⊕ Co → X → ℝ) (S : Fi ⊕ Co → X → ℝ≥0∞) (hS : ∀ u v, ‖σ u v‖ₑ ≤ S u v)
    {d : ℕ} (F : MKern Fi Co N d) (Φ : EK (Fi ⊕ Co) N d) (h : ∀ s, ‖F s‖ₑ ≤ Φ s) (s : Fin d → X × LieIdx N) :
    ‖∑' e : Fin d → Fi ⊕ Co, (∏ i, σ (e i) (s i).1) * F (fun i => (e i, (s i).2))‖ₑ ≤ esubst S Φ s :=
  enorm_tsum_le_of fun _ => enorm_mul_le_of (enorm_prod_le_of _ fun _ => hS _ _) (h _)

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}
variable [DecidableEq Fi] [DecidableEq Co]

/-- The slot kernels of the substitutions `ϑA + (1-ϑ)JB`, `0 ≤ ϑ ≤ 1`, are dominated by `S`. -/
def SlotDom (J : Fi → Co → ℝ) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) : Prop :=
  ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ u v, ‖slotTheta J ϑ u v‖ₑ ≤ S u v

theorem bracket_le (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) (J : Fi → Co → ℝ)
    (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (hS : SlotDom J S) (P : MFam Fi Co N) (Φ : EF Fi Co N)
    (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (x : Fi) (α : LieIdx N) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    ‖MFam.bracket Γ J P x α d s‖ₑ ≤ ebracket G S Φ x α d s := by
  set M := ebracket G S Φ x α d s
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  have hpt : ∀ ϑ ∈ Set.uIoc (0 : ℝ) 1, ‖MKern.substSlots (slotTheta J ϑ)
      (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α) d) s‖ ≤ M.toReal := by
    intro ϑ hϑ
    rw [Set.uIoc_of_le zero_le_one] at hϑ
    have hϑ' : ϑ ∈ Set.Icc (0 : ℝ) 1 := ⟨hϑ.1.le, hϑ.2⟩
    have ht : |1 - ϑ ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [hϑ'.1, hϑ'.2]
    have h1 := subst_le (slotTheta J ϑ) S (hS ϑ hϑ') _ _
      (heat_le Γ G hG ht _ _ (dfine_le P Φ h x α) d) s
    exact (enorm_le_iff_norm_le_toReal hM).1 h1
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_one, mul_one] at h2
  exact (enorm_le_iff_norm_le_toReal hM).2 h2

omit [DecidableEq Fi] in
theorem gaussAvg_le (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) (J : Fi → Co → ℝ)
    (SJ : Fi ⊕ Co → Co → ℝ≥0∞) (hSJ : ∀ u c, ‖slotS J u c‖ₑ ≤ SJ u c) (P : MFam Fi Co N) (Φ : EF Fi Co N)
    (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (d : ℕ) (s : Fin d → Co × LieIdx N) :
    ‖MFam.gaussAvg Γ J P d s‖ₑ ≤ esubst SJ (eheat G Φ d) s :=
  subst_le (slotS J) SJ hSJ _ _ (heat_le Γ G hG (by norm_num) P Φ h d) s

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

/-- The largest distance of a slot from the origin. -/
def rad {X : Type} (pos : X → Pt ℤ) {d : ℕ} (s : Fin d → X × LieIdx N) : ℕ :=
  Finset.univ.sup fun i => pdist (pos (s i).1) 0

/-- The weight `e^{ν max(ρ, rad s)}`. -/
def wt {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (ρ : ℕ) {d : ℕ} (s : Fin d → X × LieIdx N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ν * (max ρ (rad pos s) : ℕ)))

/-- The anchored norm with base radius `ρ`. -/
def AN {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (ρ : ℕ) {d : ℕ} (Φ : EK X N d) : ℝ≥0∞ :=
  ∑' s, wt pos ν ρ s * Φ s

/-- The anchored norm of a family (base `0`). -/
def FN {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (P : (d : ℕ) → EK X N d) : ℝ≥0∞ :=
  ∑' d, AN pos ν 0 (P d)

theorem ofReal_exp_le {ν : ℝ} (hν : 0 ≤ ν) {a b : ℕ} (h : a ≤ b) :
    ENNReal.ofReal (Real.exp (ν * a)) ≤ ENNReal.ofReal (Real.exp (ν * b)) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hν))

theorem ofReal_exp_add_nat (ν : ℝ) (a b : ℕ) :
    ENNReal.ofReal (Real.exp (ν * ((a + b : ℕ) : ℝ))) =
      ENNReal.ofReal (Real.exp (ν * a)) * ENNReal.ofReal (Real.exp (ν * b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  push_cast; ring_nf

theorem wt_le_of {X X' : Type} (pos : X → Pt ℤ) (pos' : X' → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) {ρ ρ' : ℕ} {d d' : ℕ}
    (s : Fin d → X × LieIdx N) (s' : Fin d' → X' × LieIdx N) (h : max ρ (rad pos s) ≤ max ρ' (rad pos' s')) :
    wt pos ν ρ s ≤ wt pos' ν ρ' s' :=
  ofReal_exp_le hν h

theorem le_rad {X : Type} (pos : X → Pt ℤ) {d : ℕ} (s : Fin d → X × LieIdx N) (i : Fin d) :
    pdist (pos (s i).1) 0 ≤ rad pos s :=
  Finset.le_sup (f := fun i => pdist (pos (s i).1) 0) (Finset.mem_univ i)

theorem rad_le {X : Type} (pos : X → Pt ℤ) {d : ℕ} (s : Fin d → X × LieIdx N) {m : ℕ}
    (h : ∀ i, pdist (pos (s i).1) 0 ≤ m) : rad pos s ≤ m :=
  Finset.sup_le fun i _ => h i

theorem rad_perm {X : Type} (pos : X → Pt ℤ) {d : ℕ} (s : Fin d → X × LieIdx N) (σ : Equiv.Perm (Fin d)) :
    rad pos (s ∘ σ) = rad pos s :=
  le_antisymm (rad_le pos _ fun i => le_rad pos s (σ i))
    (rad_le pos _ fun i => by simpa using le_rad pos (s ∘ σ) (σ.symm i))

theorem rad_cons {X : Type} (pos : X → Pt ℤ) {d : ℕ} (a : X × LieIdx N) (s : Fin d → X × LieIdx N) :
    rad pos (Fin.cons a s : Fin (d + 1) → X × LieIdx N) = max (pdist (pos a.1) 0) (rad pos s) := by
  refine le_antisymm (rad_le pos _ fun i => ?_) (max_le ?_ (rad_le pos _ fun i => ?_))
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp only [Fin.cons_succ]; exact le_max_of_le_right (le_rad pos s i)
  · simpa using le_rad pos (Fin.cons a s : Fin (d + 1) → X × LieIdx N) 0
  · simpa using le_rad pos (Fin.cons a s : Fin (d + 1) → X × LieIdx N) i.succ

theorem AN_mono {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (ρ : ℕ) {d : ℕ} {Φ Ψ : EK X N d} (h : ∀ s, Φ s ≤ Ψ s) :
    AN pos ν ρ Φ ≤ AN pos ν ρ Ψ :=
  ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _

theorem AN_const_mul {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (ρ : ℕ) {d : ℕ} (c : ℝ≥0∞) (Φ : EK X N d) :
    AN pos ν ρ (fun s => c * Φ s) = c * AN pos ν ρ Φ := by
  unfold AN
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun s => by ring

theorem AN_zero {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (ρ : ℕ) {d : ℕ} : AN pos ν ρ (0 : EK X N d) = 0 := by
  simp [AN]

theorem AN_esym_le {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (ρ : ℕ) {d : ℕ} (Φ : EK X N d) :
    AN pos ν ρ (esym Φ) ≤ AN pos ν ρ Φ := by
  unfold AN esym
  have h1 : ∀ σ : Equiv.Perm (Fin d), ∑' s, wt pos ν ρ s * Φ (s ∘ σ) = ∑' s, wt pos ν ρ s * Φ s := by
    intro σ
    calc ∑' s, wt pos ν ρ s * Φ (s ∘ σ) = ∑' s, wt pos ν ρ (s ∘ σ) * Φ (s ∘ σ) := by
          refine tsum_congr fun s => ?_
          unfold wt
          rw [rad_perm]
      _ = ∑' s, wt pos ν ρ s * Φ s :=
          (Equiv.arrowCongr σ.symm (Equiv.refl _)).tsum_eq (fun s => wt pos ν ρ s * Φ s)
  refine le_of_eq ?_
  calc ∑' s, wt pos ν ρ s * ((d.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin d), Φ (s ∘ σ))
      = (d.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∑' s, wt pos ν ρ s * Φ (s ∘ σ) := by
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun s => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
    _ = (d.factorial : ℝ≥0∞)⁻¹ * ((d.factorial : ℝ≥0∞) * ∑' s, wt pos ν ρ s * Φ s) := by
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑' s, wt pos ν ρ s * Φ s := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

theorem rad_traceArg (pos : Fi ⊕ Co → Pt ℤ) {d : ℕ} (t : Fi × Fi × LieIdx N) (s : Fin d → MSlot Fi Co N) :
    rad pos s ≤ rad pos (traceArg t s) := by
  unfold traceArg
  rw [rad_cons, rad_cons]
  exact le_max_of_le_right (le_max_right _ _)

theorem lapc_le {d D : ℕ} (h : d + 2 ≤ D) :
    ENNReal.ofReal (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) ≤ (D : ℝ≥0∞) ^ 2 := by
  rw [show (D : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((D : ℝ) ^ 2) by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]]
  refine ENNReal.ofReal_le_ofReal ?_
  have h' : (d : ℝ) + 2 ≤ D := by exact_mod_cast h
  nlinarith

/-- The constant of the heat semigroup in degree at most `D`: `Σ_{k ≤ D} (D² g)^k`. -/
def heatC (D : ℕ) (g : ℝ≥0∞) : ℝ≥0∞ := ∑ k ∈ Finset.range (D + 1), ((D : ℝ≥0∞) ^ 2 * g) ^ k

theorem heatC_ne_top (D : ℕ) {g : ℝ≥0∞} (hg : g ≠ ⊤) : heatC D g ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) hg)

/-- A tuple of slots as its links and its colours. -/
theorem tsum_split_colours {X : Type} {d : ℕ} (f : (Fin d → X × LieIdx N) → ℝ≥0∞) :
    ∑' s, f s = ∑' v : Fin d → X, ∑' α : Fin d → LieIdx N, f (fun i => (v i, α i)) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => X) (fun _ => LieIdx N)).symm.tsum_eq, ENNReal.tsum_prod']
  rfl

theorem wt_cons (pos : Fi ⊕ Co → Pt ℤ) (ν : ℝ) {d : ℕ} (x : Fi) (α : LieIdx N) (s : Fin d → MSlot Fi Co N) :
    wt pos ν (pdist (pos (Sum.inl x)) 0) s = wt pos ν 0 (Fin.cons (Sum.inl x, α) s : Fin (d + 1) → MSlot Fi Co N) := by
  unfold wt
  rw [rad_cons]
  simp

theorem AN_edfine_le (pos : Fi ⊕ Co → Pt ℤ) (ν : ℝ) (Φ : EF Fi Co N) (d : ℕ) :
    ∑' q : Fi × LieIdx N, AN pos ν (pdist (pos (Sum.inl q.1)) 0) (edfine Φ q.1 q.2 d) ≤
      ((d : ℝ≥0∞) + 1) * AN pos ν 0 (Φ (d + 1)) := by
  have hinj : Injective fun p : (Fi × LieIdx N) × (Fin d → MSlot Fi Co N) =>
      (Fin.cons (Sum.inl p.1.1, p.1.2) p.2 : Fin (d + 1) → MSlot Fi Co N) := by
    rintro ⟨⟨x, α⟩, s⟩ ⟨⟨x', α'⟩, s'⟩ h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero, Prod.mk.injEq, Sum.inl.injEq] at h0
    have hs : s = s' := funext fun k => by simpa using congrFun h k.succ
    obtain ⟨rfl, rfl⟩ := h0
    rw [hs]
  unfold AN edfine
  calc ∑' q : Fi × LieIdx N, ∑' s, wt pos ν (pdist (pos (Sum.inl q.1)) 0) s *
        (((d : ℝ≥0∞) + 1) * esym (Φ (d + 1)) (Fin.cons (Sum.inl q.1, q.2) s))
      = ((d : ℝ≥0∞) + 1) * ∑' p : (Fi × LieIdx N) × (Fin d → MSlot Fi Co N),
          wt pos ν 0 (Fin.cons (Sum.inl p.1.1, p.1.2) p.2 : Fin (d + 1) → MSlot Fi Co N) *
            esym (Φ (d + 1)) (Fin.cons (Sum.inl p.1.1, p.1.2) p.2) := by
        rw [ENNReal.tsum_prod' (f := fun p : (Fi × LieIdx N) × (Fin d → MSlot Fi Co N) =>
          wt pos ν 0 (Fin.cons (Sum.inl p.1.1, p.1.2) p.2 : Fin (d + 1) → MSlot Fi Co N) *
            esym (Φ (d + 1)) (Fin.cons (Sum.inl p.1.1, p.1.2) p.2)), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun q => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun s => ?_
        rw [wt_cons pos ν q.1 q.2 s]
        ring
    _ ≤ ((d : ℝ≥0∞) + 1) * ∑' u, wt pos ν 0 u * esym (Φ (d + 1)) u :=
        mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun u => wt pos ν 0 u * esym (Φ (d + 1)) u)) _
    _ ≤ ((d : ℝ≥0∞) + 1) * ∑' u, wt pos ν 0 u * Φ (d + 1) u :=
        mul_le_mul_right (AN_esym_le pos ν 0 _) _

theorem rad_subst_le (pos : Fi ⊕ Co → Pt ℤ) {X : Type} (posX : X → Pt ℤ) {d : ℕ} (e : Fin d → Fi ⊕ Co)
    (v : Fin d → X) (α : Fin d → LieIdx N) (ρ : ℕ) :
    max ρ (rad posX (fun i => (v i, α i))) ≤
      max ρ (rad pos (fun i => (e i, α i))) + ∑ i, pdist (pos (e i)) (posX (v i)) := by
  refine max_le (le_add_right (le_max_left _ _)) (rad_le posX _ fun i => ?_)
  show pdist (posX (v i)) 0 ≤ _
  have h1 := YMFlow.Lib.LatticeSym.pdist_triangle (posX (v i)) (pos (e i)) 0
  rw [YMFlow.Lib.LatticeSym.pdist_comm' (posX (v i)) (pos (e i))] at h1
  have h2 : pdist (pos (e i)) 0 ≤ rad pos (fun i => (e i, α i)) := le_rad pos (fun i => (e i, α i)) i
  have h3 : pdist (pos (e i)) (posX (v i)) ≤ ∑ i, pdist (pos (e i)) (posX (v i)) :=
    Finset.single_le_sum (f := fun i => pdist (pos (e i)) (posX (v i))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h4 := le_max_right ρ (rad pos (fun i => (e i, α i)))
  omega

theorem natmul_AN_le_FN {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (D : ℕ) (P : (d : ℕ) → EK X N d)
    (hP : ∀ d, D < d → P d = 0) (e : ℕ) : (e : ℝ≥0∞) * AN pos ν 0 (P e) ≤ (D : ℝ≥0∞) * FN pos ν P := by
  by_cases he : e ≤ D
  · exact mul_le_mul' (by exact_mod_cast he) (ENNReal.le_tsum (f := fun d => AN pos ν 0 (P d)) e)
  · rw [hP e (by omega), AN_zero, mul_zero]; exact zero_le

theorem edfine_deg (Φ : EF Fi Co N) (D : ℕ) (hΦ : Φ.DegLE D) (x : Fi) (α : LieIdx N) :
    (edfine Φ x α).DegLE D := fun e he => edfine_zero_of Φ x α e (hΦ _ (by omega))

/-- The weighted row sums of a nonnegative slot kernel are at most `M`. -/
def RowBound {X Y : Type} (posX : X → Pt ℤ) (posY : Y → Pt ℤ) (ν : ℝ) (S : X → Y → ℝ≥0∞) (M : ℝ≥0∞) : Prop :=
  ∀ u, ∑' v, ENNReal.ofReal (Real.exp (ν * pdist (posX u) (posY v))) * S u v ≤ M

/-- The largest distance of the slots of a tuple from the fine link `y`. -/
def dlt (pos : Fi ⊕ Co → Pt ℤ) (y : Fi) {e : ℕ} (s : Fin e → MSlot Fi Co N) : ℕ :=
  Finset.univ.sup fun k => pdist (pos (Sum.inl y)) (pos (s k).1)

theorem rad_le_dlt (pos : Fi ⊕ Co → Pt ℤ) (x y : Fi) {e : ℕ} (s : Fin e → MSlot Fi Co N) :
    rad pos s ≤ pdist (pos (Sum.inl x)) 0 + pdist (pos (Sum.inl x)) (pos (Sum.inl y)) + dlt pos y s := by
  refine rad_le pos s fun k => ?_
  have h1 := YMFlow.Lib.LatticeSym.pdist_triangle (pos (s k).1) (pos (Sum.inl y)) 0
  have h2 := YMFlow.Lib.LatticeSym.pdist_triangle (pos (Sum.inl y)) (pos (Sum.inl x)) 0
  have h3 : pdist (pos (Sum.inl y)) (pos (s k).1) ≤ dlt pos y s :=
    Finset.le_sup (f := fun k => pdist (pos (Sum.inl y)) (pos (s k).1)) (Finset.mem_univ k)
  rw [YMFlow.Lib.LatticeSym.pdist_comm' (pos (s k).1) (pos (Sum.inl y))] at h1
  rw [YMFlow.Lib.LatticeSym.pdist_comm' (pos (Sum.inl y)) (pos (Sum.inl x))] at h2
  omega

/-- The bound of the derivatives of the vertex polynomial in the norm with one slot fixed. -/
def YBound (pos : Fi ⊕ Co → Pt ℤ) (ν : ℝ) (Ψ : EF Fi Co N) (YB : ℝ≥0∞) : Prop :=
  ∀ (e : ℕ) (y : Fi) (α : LieIdx N), ∑' s : Fin e → MSlot Fi Co N,
    ENNReal.ofReal (Real.exp (ν * dlt pos y s)) * edfine Ψ y α e s ≤ YB

/-- The equivalence `t = (x, y, α) ↦ ((x, α), y)`. -/
def tEquiv : Fi × Fi × LieIdx N ≃ (Fi × LieIdx N) × Fi where
  toFun t := ((t.1, t.2.2), t.2.1)
  invFun q := (q.1.1, q.2, q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem FN_eq_sum {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (D : ℕ) (P : (d : ℕ) → EK X N d)
    (hP : ∀ d, D < d → P d = 0) : FN pos ν P = ∑ d ∈ Finset.range (D + 1), AN pos ν 0 (P d) := by
  unfold FN
  refine tsum_eq_sum fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [hP d (by omega), AN_zero]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The majorant `C e^{-c|x-y|}` of `Γ` on the fine slots. -/
def Gm (b : ℕ) (c C : ℝ) (x y : FineZ b) : ℝ≥0∞ := ENNReal.ofReal (C * Real.exp (-(c * pdist x.1.1 y.1.1)))

/-- The majorant `C e^{-c|x-by|}` of `J`. -/
def Jm (b : ℕ) (c C : ℝ) (x : FineZ b) (f : Link ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * Real.exp (-(c * pdist x.1.1 (coarseZ b f.1))))

/-- The majorant of the slot kernels of `ϑA + (1-ϑ)JB`, `0 ≤ ϑ ≤ 1`. -/
def Sm (b : ℕ) (c C : ℝ) : FineZ b ⊕ Link ℤ → FineZ b ⊕ Link ℤ → ℝ≥0∞
  | Sum.inl x, Sum.inl x' => if x = x' then 1 else 0
  | Sum.inl x, Sum.inr f => Jm b c C x f
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr f', Sum.inr f => if f' = f then 1 else 0

/-- The majorant of the slot kernel of `S_J`. -/
def SJm (b : ℕ) (c C : ℝ) : FineZ b ⊕ Link ℤ → Link ℤ → ℝ≥0∞
  | Sum.inl x, f => Jm b c C x f
  | Sum.inr f', f => if f' = f then 1 else 0

theorem term_le {c C ν : ℝ} (hC : 0 ≤ C) (hν : ν ≤ c / 2) (n : ℕ) :
    ENNReal.ofReal (Real.exp (ν * n)) * ENNReal.ofReal (C * Real.exp (-(c * n))) ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * n))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem tsum_ite_eq_one {X : Type} [DecidableEq X] (u : X) (w : X → ℝ≥0∞) (hw : w u = 1) :
    ∑' v, w v * (if u = v then 1 else 0) = 1 := by
  rw [tsum_eq_single u (fun v hv => by simp [Ne.symm hv])]
  simp [hw]

theorem ofReal_exp_self (ν : ℝ) (p : Pt ℤ) : ENNReal.ofReal (Real.exp (ν * pdist p p)) = 1 := by
  have : pdist p p = 0 := by simp [pdist, YMFlow.M2.CoordAbsLaws.zero]
  simp [this]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem gam_dom (K : Construction N ε) (Kq : Kern) {c C : ℝ}
    (hΓ : ∀ e e', |Kq.gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e'))) (x y : FineZ K.b) :
    ‖gammaZ K Kq x y‖ₑ ≤ Gm K.b c C x y := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hΓ x.1 y.1)

theorem j_dom (K : Construction N ε) (Kq : Kern) {c C : ℝ}
    (hJ : ∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1))))
    (x : FineZ K.b) (f : Link ℤ) : ‖jZ K Kq x f‖ₑ ≤ Jm K.b c C x f := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hJ x.1 f)

theorem slot_dom (K : Construction N ε) (Kq : Kern) {c C : ℝ}
    (hJ : ∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1)))) :
    SlotDom (jZ K Kq) (Sm K.b c C) := by
  intro ϑ hϑ u v
  rcases u with x | f' <;> rcases v with x' | f
  · simp only [slotTheta, Sm]
    split_ifs
    · rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hϑ.1]
      exact ENNReal.ofReal_le_one.2 hϑ.2
    · simp
  · simp only [slotTheta, Sm]
    rw [enorm_mul]
    have h1 : ‖1 - ϑ‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by linarith [hϑ.2])]
      exact ENNReal.ofReal_le_one.2 (by linarith [hϑ.1])
    calc ‖1 - ϑ‖ₑ * ‖jZ K Kq x f‖ₑ ≤ 1 * Jm K.b c C x f := mul_le_mul' h1 (j_dom K Kq hJ x f)
      _ = _ := one_mul _
  · simp [slotTheta, Sm]
  · simp only [slotTheta, Sm]
    split_ifs <;> simp

theorem slotS_dom (K : Construction N ε) (Kq : Kern) {c C : ℝ}
    (hJ : ∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1))))
    (u : FineZ K.b ⊕ Link ℤ) (f : Link ℤ) : ‖slotS (jZ K Kq) u f‖ₑ ≤ SJm K.b c C u f := by
  rcases u with x | f'
  · exact j_dom K Kq hJ x f
  · simp only [slotS, SJm]
    split_ifs <;> simp

theorem Gm_le {b : ℕ} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (x y : FineZ b) :
    Gm b c C x y ≤ ENNReal.ofReal C := by
  refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC ?_)
  exact Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) (pdist x.1.1 y.1.1); nlinarith)

theorem pdist_le_posDiam {X : Type} (pos : X → Pt ℤ) {d : ℕ} (es : Fin d → X) (a b : Fin d) :
    pdist (pos (es a)) (pos (es b)) ≤ YMFlow.M2.posDiam pos es :=
  Finset.le_sup (f := fun st : Fin d × Fin d => pdist (pos (es st.1)) (pos (es st.2))) (Finset.mem_univ (a, b))

/-- The slot-fixed sum is at most `kernANorm`. -/
theorem slot_tsum_le {X : Type} (pos : X → Pt ℤ) (r : ℝ) {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) (x : X)
    (i : Fin d) :
    ∑' u : {u : Fin d → X × LieIdx N // (u i).1 = x},
      ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos (fun k => (u.1 k).1))) * ‖F u.1‖ₑ ≤ YMFlow.M2.kernANorm pos r F := by
  let e : {u : Fin d → X × LieIdx N // (u i).1 = x} ≃ {es : Fin d → X // es i = x} × (Fin d → LieIdx N) :=
    { toFun := fun u => (⟨fun k => (u.1 k).1, u.2⟩, fun k => (u.1 k).2)
      invFun := fun p => ⟨fun k => (p.1.1 k, p.2 k), p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun x i => ∑' es : {es : Fin d → X // es i = x},
    ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos es.1)) *
      ∑ α : Fin d → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)) x i)
  refine tsum_congr fun es => ?_
  rw [tsum_fintype, Finset.mul_sum]
  rfl

theorem esym_cons_le (b : ℕ) {ν : ℝ} (hν : 0 ≤ ν) {e : ℕ} (F : MKern (FineZ b) (Link ℤ) N (e + 1)) (y : FineZ b)
    (α : LieIdx N) :
    ∑' s : Fin e → MSlot (FineZ b) (Link ℤ) N, ENNReal.ofReal (Real.exp (ν * dlt (YMFlow.M2.posZ b) y s)) *
      esym (fun u => ‖F u‖ₑ) (Fin.cons (Sum.inl y, α) s) ≤ YMFlow.M2.kernANorm (YMFlow.M2.posZ b) ν F := by
  unfold esym
  set a : MSlot (FineZ b) (Link ℤ) N := (Sum.inl y, α)
  have h1 : ∀ σ : Equiv.Perm (Fin (e + 1)), ∑' s : Fin e → MSlot (FineZ b) (Link ℤ) N,
      ENNReal.ofReal (Real.exp (ν * dlt (YMFlow.M2.posZ b) y s)) * ‖F ((Fin.cons a s : Fin (e + 1) → _) ∘ σ)‖ₑ ≤
        YMFlow.M2.kernANorm (YMFlow.M2.posZ b) ν F := by
    intro σ
    set i := σ.symm 0
    let φ : (Fin e → MSlot (FineZ b) (Link ℤ) N) → {u : Fin (e + 1) → MSlot (FineZ b) (Link ℤ) N // (u i).1 = Sum.inl y} :=
      fun s => ⟨(Fin.cons a s : Fin (e + 1) → _) ∘ σ, by simp [i, a]⟩
    have hφ : Injective φ := by
      intro s s' h
      have h' := congrArg Subtype.val h
      funext k
      have := congrFun h' (σ.symm k.succ)
      simpa [φ] using this
    refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective hφ _).trans (slot_tsum_le (YMFlow.M2.posZ b) ν F _ i))
    refine ENNReal.tsum_le_tsum fun s => mul_le_mul_left (ofReal_exp_le hν ?_) _
    refine Finset.sup_le fun k _ => ?_
    have := pdist_le_posDiam (YMFlow.M2.posZ b) (fun k => ((φ s).1 k).1) i (σ.symm k.succ)
    simpa [φ, i, a] using this
  calc ∑' s, ENNReal.ofReal (Real.exp (ν * dlt (YMFlow.M2.posZ b) y s)) *
        (((e + 1).factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), ‖F ((Fin.cons a s : Fin (e + 1) → _) ∘ σ)‖ₑ)
      = ((e + 1).factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), ∑' s,
          ENNReal.ofReal (Real.exp (ν * dlt (YMFlow.M2.posZ b) y s)) * ‖F ((Fin.cons a s : Fin (e + 1) → _) ∘ σ)‖ₑ := by
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun s => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ ((e + 1).factorial : ℝ≥0∞)⁻¹ * ∑ _σ : Equiv.Perm (Fin (e + 1)), YMFlow.M2.kernANorm (YMFlow.M2.posZ b) ν F :=
        mul_le_mul_right (Finset.sum_le_sum fun σ _ => h1 σ) _
    _ = YMFlow.M2.kernANorm (YMFlow.M2.posZ b) ν F := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

theorem ybound (b : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (Y : MFam (FineZ b) (Link ℤ) N) (i : ℕ)
    (hY : ∀ d, i + 3 < d → Y d = 0) {CY : ℝ≥0∞} (hK : ∀ d, YMFlow.M2.kernANorm (YMFlow.M2.posZ b) ν (Y d) ≤ CY) :
    YBound (YMFlow.M2.posZ b) ν (fun d s => ‖Y d s‖ₑ) (((i + 3 : ℕ) : ℝ≥0∞) * CY) := by
  intro e y α
  unfold edfine
  by_cases he : e + 1 ≤ i + 3
  · calc ∑' s, ENNReal.ofReal (Real.exp (ν * dlt (YMFlow.M2.posZ b) y s)) *
          (((e : ℝ≥0∞) + 1) * esym (fun u => ‖Y (e + 1) u‖ₑ) (Fin.cons (Sum.inl y, α) s))
        = ((e : ℝ≥0∞) + 1) * ∑' s, ENNReal.ofReal (Real.exp (ν * dlt (YMFlow.M2.posZ b) y s)) *
            esym (fun u => ‖Y (e + 1) u‖ₑ) (Fin.cons (Sum.inl y, α) s) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun s => by ring
      _ ≤ ((i + 3 : ℕ) : ℝ≥0∞) * CY := by
          refine mul_le_mul' ?_ ((esym_cons_le b hν (Y (e + 1)) y α).trans (hK _))
          exact_mod_cast he
  · have h0 : Y (e + 1) = 0 := hY _ (by omega)
    simp [h0, esym]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem pdist_coarseZ_ge {b : ℕ} (hb : b ≠ 0) (y : Pt ℤ) : pdist y 0 ≤ pdist (coarseZ b y) 0 := by
  rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
  intro k
  refine le_trans ?_ (YMFlow.Lib.LatticeSym.natAbs_le_pdist _ _ k)
  simp only [coarseZ, Pi.zero_apply, sub_zero, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hb)

/-- The anchored norm of a kernel of degree `d` of the input, all slots fine. -/
theorem AN_toFine_le (b : ℕ) {ν : ℝ} (f : ZPoly N) (d : ℕ) :
    AN (YMFlow.M2.posZ b) ν 0 (fun s => ‖ZPoly.toFine b f d s‖ₑ) ≤
      ∑' s : Fin d → Link ℤ × LieIdx N, ENNReal.ofReal (Real.exp (ν * tupleRadius (fun i => (s i).1))) *
        ‖f d s‖ₑ := by
  let φ : (Fin d → FineZ b × LieIdx N) → (Fin d → MSlot (FineZ b) (Link ℤ) N) :=
    fun t i => (Sum.inl (t i).1, (t i).2)
  have hφ : Injective φ := by
    intro t t' h
    funext i
    have := congrFun h i
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at this
    exact Prod.ext this.1 this.2
  have hsupp : support (fun s => wt (YMFlow.M2.posZ b) ν 0 s * ‖ZPoly.toFine b f d s‖ₑ) ⊆ Set.range φ := by
    intro s hs
    by_cases h : ∀ i, (s i).1.isLeft = true
    · refine ⟨fun i => ((s i).1.getLeft (h i), (s i).2), funext fun i => ?_⟩
      simp only [φ, Sum.inl_getLeft]
    · exfalso
      exact hs (by simp [ZPoly.toFine, fineSlots, h])
  unfold AN
  rw [← hφ.tsum_eq hsupp]
  let ψ : (Fin d → FineZ b × LieIdx N) → (Fin d → Link ℤ × LieIdx N) := fun t i => ((t i).1.1, (t i).2)
  have hψ : Injective ψ := by
    intro t t' h
    funext i
    have := congrFun h i
    simp only [ψ, Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective hψ _)
  refine tsum_congr fun t => ?_
  have h1 : ∀ i, ((φ t i).1).isLeft = true := fun i => rfl
  simp only [ZPoly.toFine, fineSlots, dif_pos h1]
  congr 1

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem wnorm_mono {ν ν' : ℝ} (h : ν' ≤ ν) (f : ZPoly N) : ZPoly.wnorm ν' f ≤ ZPoly.wnorm ν f := by
  refine ENNReal.tsum_le_tsum fun d => ENNReal.tsum_le_tsum fun es => mul_le_mul' ?_ le_rfl
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

theorem FN_mono {X : Type} (pos : X → Pt ℤ) (ν : ℝ) {P Q : (d : ℕ) → EK X N d} (h : ∀ d s, P d s ≤ Q d s) :
    FN pos ν P ≤ FN pos ν Q :=
  ENNReal.tsum_le_tsum fun d => AN_mono pos ν 0 (h d)

theorem toFine_degLE (b : ℕ) {f : ZPoly N} {D : ℕ} (hf : f.DegLE D) :
    EF.DegLE (fun d s => ‖ZPoly.toFine b f d s‖ₑ) D := by
  intro d hd
  funext s
  simp [ZPoly.toFine, fineSlots, hf d hd]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem summable_abs_of_enorm {ι : Type} (f : ι → ℝ) (U : ι → ℝ≥0∞) (h : ∀ i, ‖f i‖ₑ ≤ U i)
    (hU : ∑' i, U i ≠ ⊤) : Summable fun i => |f i| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) (ENNReal.summable_toReal hU)
  rw [← Real.norm_eq_abs]
  exact (enorm_le_iff_norm_le_toReal (ENNReal.ne_top_of_tsum_ne_top hU i)).1 (h i)

/-- The plain sum of a nonnegative kernel. -/
def TS {X : Type} {d : ℕ} (Φ : EK X N d) : ℝ≥0∞ := ∑' s, Φ s

theorem AN_zero_rate {X : Type} (pos : X → Pt ℤ) (ρ : ℕ) {d : ℕ} (Φ : EK X N d) : AN pos 0 ρ Φ = TS Φ := by
  simp [AN, wt, TS]

theorem TS_le_FN {X : Type} (pos : X → Pt ℤ) (Φ : (d : ℕ) → EK X N d) (d : ℕ) : TS (Φ d) ≤ FN pos 0 Φ := by
  rw [← AN_zero_rate pos 0]
  exact ENNReal.le_tsum (f := fun d => AN pos 0 0 (Φ d)) d

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Fi Co : Type}

theorem esym_degLE {Φ : EF Fi Co N} {D : ℕ} (hΦ : Φ.DegLE D) : EF.DegLE (fun d => esym (Φ d)) D := by
  intro e he
  show esym (Φ e) = 0
  rw [hΦ e he, esym_zero]

theorem TS_esym_le {X : Type} {d : ℕ} (Φ : EK X N d) : TS (esym Φ) ≤ TS Φ := by
  have h := AN_esym_le (fun _ : X => (0 : Pt ℤ)) 0 0 Φ
  rwa [AN_zero_rate, AN_zero_rate] at h

theorem esubst_ne_top {X : Type} (T : Fi ⊕ Co → X → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ ⊤) (hT : ∀ u v, T u v ≤ t)
    {d : ℕ} (Φ : EK (Fi ⊕ Co) N d) (hΦ : TS Φ ≠ ⊤) (s : Fin d → X × LieIdx N) : esubst T Φ s ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := d) ht) hΦ) ?_
  have hinj : Injective fun e : Fin d → Fi ⊕ Co => (fun i => (e i, (s i).2) : Fin d → MSlot Fi Co N) :=
    fun e e' h => funext fun i => congrArg Prod.fst (congrFun h i)
  unfold esubst
  calc ∑' e : Fin d → Fi ⊕ Co, (∏ i, T (e i) (s i).1) * Φ (fun i => (e i, (s i).2))
      ≤ ∑' e : Fin d → Fi ⊕ Co, t ^ d * Φ (fun i => (e i, (s i).2)) := by
        refine ENNReal.tsum_le_tsum fun e => mul_le_mul' ?_ le_rfl
        simpa using Finset.prod_le_prod' (s := Finset.univ) fun i _ => hT (e i) (s i).1
    _ = t ^ d * ∑' e : Fin d → Fi ⊕ Co, Φ (fun i => (e i, (s i).2)) := ENNReal.tsum_mul_left
    _ ≤ t ^ d * TS Φ := mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective hinj Φ)

theorem FN_edfine_ne_top (pos : Fi ⊕ Co → Pt ℤ) {Φ : EF Fi Co N} {D : ℕ} (hΦ : Φ.DegLE D)
    (hF : FN pos 0 Φ ≠ ⊤) (x : Fi) (α : LieIdx N) : FN pos 0 (edfine Φ x α) ≠ ⊤ := by
  rw [FN_eq_sum pos 0 D _ (edfine_deg Φ D hΦ x α)]
  refine ENNReal.sum_ne_top.2 fun d _ => ?_
  have h1 := AN_edfine_le pos 0 Φ d
  have h2 : AN pos 0 0 (edfine Φ x α d) ≤
      ∑' q : Fi × LieIdx N, AN pos 0 (pdist (pos (Sum.inl q.1)) 0) (edfine Φ q.1 q.2 d) := by
    rw [AN_zero_rate]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (f := fun q : Fi × LieIdx N =>
      AN pos 0 (pdist (pos (Sum.inl q.1)) 0) (edfine Φ q.1 q.2 d)) (x, α))
    rw [AN_zero_rate]
  refine ne_top_of_le_ne_top ?_ (h2.trans h1)
  refine ENNReal.mul_ne_top (by simp) ?_
  rw [AN_zero_rate]
  exact ne_top_of_le_ne_top hF (TS_le_FN pos Φ _)

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2 MeasureTheory
variable {N : ℕ} {Fi Co : Type}

theorem iterate_lapF_vanish (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y)
    (P : MFam Fi Co N) (Φ : EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (k d : ℕ)
    (hk : D < d + 2 * k) (s : Fin d → MSlot Fi Co N) : ((MFam.lapF Γ)^[k] P.symF) d s = 0 := by
  have h1 := iterate_lapF_le Γ G hG _ _ (fun d s => msym_le (P d) (Φ d) (h d) s) k d s
  rw [iterate_elapF_zero_of G _ k d (esym_degLE hΦ _ hk), Pi.zero_apply, nonpos_iff_eq_zero,
    enorm_eq_zero] at h1
  exact h1

theorem heat_eq_sum (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y)
    (P : MFam Fi Co N) (Φ : EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D) (t : ℝ)
    (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    MFam.heat Γ t P d s = ∑ k ∈ Finset.range (D + 1), t ^ k / k.factorial * ((MFam.lapF Γ)^[k] P.symF) d s := by
  unfold MFam.heat
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [iterate_lapF_vanish Γ G hG P Φ h hΦ k d (by omega) s, mul_zero]

theorem heat_cont (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y)
    (P : MFam Fi Co N) (Φ : EF Fi Co N) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) {D : ℕ} (hΦ : Φ.DegLE D)
    (d : ℕ) (s : Fin d → MSlot Fi Co N) : Continuous fun t => MFam.heat Γ t P d s := by
  have : (fun t => MFam.heat Γ t P d s) = fun t =>
      ∑ k ∈ Finset.range (D + 1), t ^ k / k.factorial * ((MFam.lapF Γ)^[k] P.symF) d s :=
    funext fun t => heat_eq_sum Γ G hG P Φ h hΦ t d s
  rw [this]
  fun_prop

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2 MeasureTheory
variable {N : ℕ} {Fi Co : Type}
variable [DecidableEq Fi] [DecidableEq Co]
variable {pos : Fi ⊕ Co → Pt ℤ} {Γ : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {G : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

omit [DecidableEq Fi] [DecidableEq Co] in
theorem edfine_le_YB {Ψ : EF Fi Co N} {YB : ℝ≥0∞} (hY : YBound pos 0 Ψ YB) (y : Fi) (α : LieIdx N) (e : ℕ)
    (s : Fin e → MSlot Fi Co N) : edfine Ψ y α e s ≤ YB := by
  refine le_trans ?_ (hY e y α)
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (f := fun s : Fin e → MSlot Fi Co N =>
    ENNReal.ofReal (Real.exp (0 * dlt pos y s)) * edfine Ψ y α e s) s)
  simp

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem Jm_le {b : ℕ} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (x : FineZ b) (f : Link ℤ) :
    Jm b c C x f ≤ ENNReal.ofReal C := by
  refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC ?_)
  exact Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) (pdist x.1.1 (coarseZ b f.1)); nlinarith)

theorem Sm_le {b : ℕ} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (u v : FineZ b ⊕ Link ℤ) :
    Sm b c C u v ≤ 1 + ENNReal.ofReal C := by
  rcases u with x | f' <;> rcases v with x' | f <;> simp only [Sm]
  · split_ifs <;> simp
  · exact (Jm_le hc hC x f).trans le_add_self
  · exact zero_le
  · split_ifs <;> simp

theorem SJm_le {b : ℕ} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (u : FineZ b ⊕ Link ℤ) (f : Link ℤ) :
    SJm b c C u f ≤ 1 + ENNReal.ofReal C := by
  rcases u with x | f' <;> simp only [SJm]
  · exact (Jm_le hc hC x f).trans le_add_self
  · split_ifs <;> simp

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

theorem sym_add {d : ℕ} (F F' : MKern Fi Co N d) : MKern.sym (F + F') = MKern.sym F + MKern.sym F' := by
  funext s
  simp [MKern.sym, Finset.sum_add_distrib, mul_add]

theorem symF_add (P Q : MFam Fi Co N) : (P + Q).symF = P.symF + Q.symF :=
  funext fun d => sym_add (P d) (Q d)

theorem dfine_add (P Q : MFam Fi Co N) (x : Fi) (α : LieIdx N) :
    MFam.dfine (P + Q) x α = MFam.dfine P x α + MFam.dfine Q x α := by
  funext d s
  simp only [MFam.dfine, Pi.add_apply, sym_add, mul_add]

theorem majorant_add {P Q : MFam Fi Co N} {Φ Ψ : EF Fi Co N} (hP : ∀ d s, ‖P d s‖ₑ ≤ Φ d s)
    (hQ : ∀ d s, ‖Q d s‖ₑ ≤ Ψ d s) : ∀ d s, ‖(P + Q) d s‖ₑ ≤ (Φ + Ψ) d s :=
  fun d s => (enorm_add_le _ _).trans (add_le_add (hP d s) (hQ d s))

theorem degLE_add {Φ Ψ : EF Fi Co N} {D : ℕ} (hΦ : Φ.DegLE D) (hΨ : Ψ.DegLE D) : (Φ + Ψ).DegLE D := by
  intro e he
  rw [Pi.add_apply, hΦ e he, hΨ e he, add_zero]

theorem FN_add {X : Type} (pos : X → Pt ℤ) (ν : ℝ) (Φ Ψ : (d : ℕ) → EK X N d) : FN pos ν (Φ + Ψ) = FN pos ν Φ + FN pos ν Ψ := by
  unfold FN AN
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun d => ?_
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun s => by simp [mul_add]

theorem substSlots_add (σ : Fi ⊕ Co → Fi ⊕ Co → ℝ) {d : ℕ} (F F' : MKern Fi Co N d) (s : Fin d → MSlot Fi Co N)
    (hF : Summable fun e : Fin d → Fi ⊕ Co => (∏ k, σ (e k) (s k).1) * F (fun k => (e k, (s k).2)))
    (hF' : Summable fun e : Fin d → Fi ⊕ Co => (∏ k, σ (e k) (s k).1) * F' (fun k => (e k, (s k).2))) :
    MKern.substSlots σ (F + F') s = MKern.substSlots σ F s + MKern.substSlots σ F' s := by
  simp only [MKern.substSlots]
  rw [← Summable.tsum_add hF hF']
  exact tsum_congr fun e => by simp [mul_add]

end YMFlow.Lib.Majorant

namespace YMFlow.Lib.Majorant

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}
variable [DecidableEq Co]

theorem substJ_add (J : Fi → Co → ℝ) {d : ℕ} (F F' : MKern Fi Co N d) (s : Fin d → Co × LieIdx N)
    (hF : Summable fun e => substTerm J F s e) (hF' : Summable fun e => substTerm J F' s e) :
    MKern.substJ J (F + F') s = MKern.substJ J F s + MKern.substJ J F' s := by
  simp only [MKern.substJ]
  rw [← Summable.tsum_add hF hF']
  exact tsum_congr fun e => by simp [substTerm, mul_add]

end YMFlow.Lib.Majorant
