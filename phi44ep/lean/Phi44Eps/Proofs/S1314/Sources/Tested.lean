module

public import Phi44Eps.Proofs.S1314.Sources.Smear
public import Phi44Eps.Proofs.S1314.Sources.Wave
import Phi44Eps.Proofs.S1314.Sources.PairJet
import Phi44Eps.Proofs.S1314.Sources.TraceBound
import Phi44Eps.Proofs.S1314.Sources.ZeroNorm
import Phi44Eps.Proofs.S1314.Sources.Laws
import Phi44Eps.Proofs.S1314.Sources.AllOrders
import Phi44Eps.Proofs.S9.LinearEquation.SoftProbe
import Phi44Eps.Proofs.S9.LinearLoss.Spread
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.LateLaw.JetForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convolution kernels that are bounded along smooth functions

Paper `paper/phi44eps.tex`, lines 5209–5225. `IsTested ε R M b` says that the bilinear form of the convolution with `b`, in units of `R`, is at most `A₁ A₂ M` for a function with derivatives of order at most two of size `A₁` in the unit ball, and a function whose
derivatives of order at most two are at most `A₂ (1+|z|)²`. The kernel of `∂²T(0)` has this property with a multiple of the second norm of `T`, and that of `tr(Q_R ∂²T)` with a multiple of the fourth norm (`exists_tested`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceFlow

open LinearLoss KernelNorm

/-- The bound of the bilinear form of a convolution. -/
structure IsTested (ε R M : ℝ) (b : Site → ℝ) : Prop where
  summable : Summable b
  even : ∀ x, b (-x) = b x
  nonneg : 0 ≤ M
  bound : ∀ (φ₁ φ₂ : Space → ℝ) (A₁ A₂ N : ℝ), 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ N → ContDiff ℝ 2 φ₁ → ContDiff ℝ 2 φ₂ → (∀ z, 1 < ‖z‖ → φ₁ z = 0) → (∀ z, N < ‖z‖ → φ₂ z = 0) → (∀ z, HasJet A₁ φ₁ z) → (∀ z, HasJet (A₂ * (1 + ‖z‖) ^ 2) φ₂ z) →
    |∑' x, unitSource ε R φ₁ x * ∑' y, unitSource ε R φ₂ y * b (y - x)| ≤ A₁ * A₂ * M

variable {ε R : ℝ} {T : SourceJet}

/-- A linear function of two directions that is translation invariant is a convolution. -/
private theorem form_eq {F : (Fin 2 → Field) → ℝ} (hF : Transfer.LinearDir F) {b : Site → ℝ} (hi : ∀ x y, F ![Pi.single x 1, Pi.single y 1] = b (y - x)) {u v : Field} (hu : u.support.Finite) (hv : v.support.Finite) :
    F ![u, v] = ∑' x, u x * ∑' y, v y * b (y - x) := by
  have e1 (v w : Field) : Function.update (![0, v] : Fin 2 → Field) 0 w = ![w, v] := by
    funext i
    fin_cases i <;> rfl
  have e2 (v w : Field) : Function.update (![v, 0] : Fin 2 → Field) 1 w = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  have h0 : (0 : Field).support.Finite := by rw [Function.support_zero]; exact Set.finite_empty
  have h1 (v : Field) (hv : v.support.Finite) : LinearEq.IsFiniteLinear fun u => F ![u, v] := fun u u' a c hu hu' => by
    have := hF ![0, v] (fun i => by fin_cases i; exacts [h0, hv]) 0 u u' a c hu hu'
    simpa only [e1] using this
  have h2 (v : Field) (hv : v.support.Finite) : LinearEq.IsFiniteLinear fun u => F ![v, u] := fun u u' a c hu hu' => by
    have := hF ![v, 0] (fun i => by fin_cases i; exacts [hv, h0]) 1 u u' a c hu hu'
    simpa only [e2] using this
  have hu' (x : Site) (hx : x ∉ hu.toFinset) : u x = 0 := by simpa using hx
  have hv' (x : Site) (hx : x ∉ hv.toFinset) : v x = 0 := by simpa using hx
  rw [finite_linear_expand (h1 v hv) hu.toFinset hu', tsum_eq_sum (s := hu.toFinset) fun x hx => by rw [hu' x hx, zero_mul]]
  refine sum_congr rfl fun x _ => ?_
  rw [finite_linear_expand (h2 _ (finite_single' x)) hv.toFinset hv', tsum_eq_sum (s := hv.toFinset) fun y hy => by rw [hv' y hy, zero_mul]]
  exact congrArg _ (sum_congr rfl fun y _ => by rw [hi])

/-! ### The trace -/

variable {Q : Site → ℝ}

private theorem trace_shift (hi : IsInvariantJet T) (x y : Site) : jetTrace Q T 2 0 ![Pi.single x 1, Pi.single y 1] = row (jetTrace Q T) (y - x) := by
  have e (a y : Site) : (fun z => (Pi.single y 1 : Field) (z - a)) = Pi.single (y + a) 1 := by
    funext z
    by_cases h : z = y + a
    · rw [h, add_sub_cancel_right, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (by rw [← h', sub_add_cancel])]
  have hfin (y x₁ x₂ : Site) (i : Fin 4) : ((Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) ![Pi.single 0 1, Pi.single y 1] (Pi.single x₁ 1)) (Pi.single x₂ 1) : Fin 4 → Field) i).support.Finite := by
    fin_cases i <;> exact finite_single' _
  rw [row, jetTrace, jetTrace, ← ((Equiv.addRight x).prodCongr (Equiv.addRight x)).tsum_eq]
  refine tsum_congr fun p => ?_
  have h1 := hi x 4 (by norm_num) 0 isSource_zero _ (hfin (y - x) p.1 p.2)
  have e1 : (fun (i : Fin 4) z => (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) ![Pi.single 0 1, Pi.single (y - x) 1] (Pi.single p.1 1)) (Pi.single p.2 1) : Fin 4 → Field) i (z - x)) =
      Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) ![Pi.single x 1, Pi.single y 1] (Pi.single (p.1 + x) 1)) (Pi.single (p.2 + x) 1) := by
    funext i
    fin_cases i
    · exact (e x 0).trans (by rw [zero_add]; rfl)
    · exact (e x (y - x)).trans (by rw [sub_add_cancel]; rfl)
    · exact e x p.1
    · exact e x p.2
  rw [e1] at h1
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, add_sub_add_right_eq_sub]
  exact congrArg _ h1

private theorem trace_neg (hT : IsSourceJet T) (hi : IsInvariantJet T) (x : Site) : row (jetTrace Q T) (-x) = row (jetTrace Q T) x := by
  have h1 := trace_shift (Q := Q) hi x 0
  rw [zero_sub] at h1
  rw [← h1, row, jetTrace, jetTrace]
  refine tsum_congr fun p => ?_
  have h2 := hT.symm 4 (by norm_num) 0 isSource_zero (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) ![Pi.single 0 1, Pi.single x 1] (Pi.single p.1 1)) (Pi.single p.2 1))
    (fun i => by fin_cases i <;> exact finite_single' _) (Equiv.swap 0 1)
  rw [← h2]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

/-! ### The two kernels -/

theorem exists_tested : ∃ C : ℝ, 0 < C ∧ ∀ {ε R : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → 2 ≤ R → ∀ {T : SourceJet}, IsSourceJet T → IsInvariantJet T → (∀ n, 1 ≤ n → jetNorm ε R T n < ⊤) → ∀ {m : ℝ}, 0 ≤ m →
    (jetNorm ε R T 2 ≤ ENNReal.ofReal m → Summable (row T) → IsTested ε R (C * m) (row T)) ∧
    (jetNorm ε R T 4 ≤ ENNReal.ofReal m → Summable (row (jetTrace (flowKernel ε R) T)) → IsTested ε R (C * m) (row (jetTrace (flowKernel ε R) T))) := by
  obtain ⟨P, hP, h1⟩ := exists_smear
  obtain ⟨C₄, hC₄, h2⟩ := exists_trace_smear
  obtain ⟨C, hC, h3⟩ := exists_moment
  refine ⟨P ^ 2 * C + C₄ * C, by positivity, fun {ε R} hε hR {T} hT hi hfin {m} hm => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hF {l : ℕ} (hl : 1 ≤ l) : Measurable (formSup (jetForm ε R T l)) := LateFixed.jetForm_measurable hT hl hR1
  -- the weights
  have hw {φ₁ φ₂ : Space → ℝ} {A₁ A₂ N : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hN : 0 ≤ N) (c1 : ContDiff ℝ 2 φ₁) (c2 : ContDiff ℝ 2 φ₂) (z1 : ∀ z, 1 < ‖z‖ → φ₁ z = 0) (z2 : ∀ z, N < ‖z‖ → φ₂ z = 0) (j1 : ∀ z, HasJet A₁ φ₁ z) (j2 : ∀ z, HasJet (A₂ * (1 + ‖z‖) ^ 2) φ₂ z) :
      ∀ i, IsWeight ((![ballWeight A₁, growthWeight A₂ (N + 1)] : Fin 2 → Space → ℝ) i) ((![φ₁, φ₂] : Fin 2 → Space → ℝ) i) := fun i => by
    fin_cases i
    · exact isWeight_ball hA₁ c1 z1 j1
    · exact isWeight_growth hA₂ hN c2 z2 j2
  have hfinish {t A₁ A₂ B : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B) (hB' : B * C ≤ P ^ 2 * C + C₄ * C) {X : ℝ≥0∞} (hX : X ≤ ENNReal.ofReal m) (h : ENNReal.ofReal |t| ≤ ENNReal.ofReal B * (ENNReal.ofReal (C * (A₁ * A₂)) * X)) : |t| ≤ A₁ * A₂ * ((P ^ 2 * C + C₄ * C) * m) := by
    have h4 : ENNReal.ofReal |t| ≤ ENNReal.ofReal (B * (C * (A₁ * A₂) * m)) := by
      rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul (by positivity)]
      exact h.trans (mul_le_mul_right (mul_le_mul_right hX _) _)
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4).trans ?_
    calc _ = A₁ * A₂ * (B * C * m) := by ring
      _ ≤ _ := by gcongr
  refine ⟨fun h hs => ⟨hs, row_neg hT hi, by positivity, fun φ₁ φ₂ A₁ A₂ N hA₁ hA₂ hN c1 c2 z1 z2 j1 j2 => ?_⟩, fun h hs => ⟨hs, trace_neg hT hi, by positivity, fun φ₁ φ₂ A₁ A₂ N hA₁ hA₂ hN c1 c2 z1 z2 j1 j2 => ?_⟩⟩
  · have hW := hw hA₁ hA₂ hN c1 c2 z1 z2 j1 j2
    have h4 := h1 hε hR1 (l := 2) (by norm_num) hT (hfin 2 (by norm_num)) hW
    have e : (fun i => unitSource ε R ((![φ₁, φ₂] : Fin 2 → Space → ℝ) i)) = ![unitSource ε R φ₁, unitSource ε R φ₂] := by
      funext i
      fin_cases i <;> rfl
    simp only [Fin.prod_univ_two] at h4
    rw [e, form_eq (F := fun q => T 2 0 q) (b := row T) (hT.linear 2 one_le_two 0 isSource_zero) (two_shift hi) (Transfer.finite_unitSource hR0 (show HasCompactSupport φ₁ from (hW 0).compact)) (Transfer.finite_unitSource hR0 (show HasCompactSupport φ₂ from (hW 1).compact))] at h4
    refine hfinish hA₁ hA₂ (B := P ^ 2) (by positivity) (by linarith [mul_pos hC₄ hC]) h (h4.trans (mul_le_mul_right ?_ _))
    exact (h3 0 1 hA₁ hA₂ (hF (by norm_num)) (formSup_shift _)).trans_eq (by rw [jetNorm, formNorm_eq_mass])
  · have hW := hw hA₁ hA₂ hN c1 c2 z1 z2 j1 j2
    have h4 := h2 hε hR hT hfin hW
    have hlin : Transfer.LinearDir fun q => jetTrace (flowKernel ε R) T 2 0 q := by
      obtain ⟨κ, -, hκ⟩ := fastFam_flowKernel ε one_pos hR1 0
      refine (Transfer.linear_tsum (F := fun y q => traceTerm (flowKernel ε R) T y 2 0 q) (fun y => linear_traceTerm _ (hT.linear 4 (by norm_num) 0 isSource_zero) y) fun x => ?_).2
      exact summable_trace_of_norms hε hR1 hT hfin ⟨κ, fun y => by simpa using hκ R ⟨hR1, le_rfl⟩ y⟩ (by norm_num) isSource_zero (finite_deltas x)
    have e : (![unitSource ε R ((![φ₁, φ₂] : Fin 2 → Space → ℝ) 0), unitSource ε R ((![φ₁, φ₂] : Fin 2 → Space → ℝ) 1)] : Fin 2 → Field) = ![unitSource ε R φ₁, unitSource ε R φ₂] := rfl
    rw [e, form_eq hlin (trace_shift hi) (Transfer.finite_unitSource hR0 (show HasCompactSupport φ₁ from (hW 0).compact)) (Transfer.finite_unitSource hR0 (show HasCompactSupport φ₂ from (hW 1).compact))] at h4
    refine hfinish hA₁ hA₂ (B := C₄) hC₄.le (by linarith [show 0 < P ^ 2 * C by positivity]) h (h4.trans (mul_le_mul_right ?_ _))
    exact (h3 0 1 hA₁ hA₂ (hF (by norm_num)) (formSup_shift _)).trans_eq (by rw [jetNorm, formNorm_eq_mass])

end Phi44Eps.Proofs.SourceFlow
