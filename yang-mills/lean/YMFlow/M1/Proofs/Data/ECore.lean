module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Proofs.Data.WBound
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YMFlow.Lib.Graphs.Graphs07
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus11

/-!
# The torus decomposition of `Ē_m`: termwise derivatives and the norm (6.4(b), (c))
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ}

/-- The properties of a level used for the sums of `Ē`: the family `e`, the function `Eb` (its torus sum),
the scale `s` of the field, the constants of the family, and the bound `B` of its torus clause. -/
structure EHyp {N : ℕ} (L : ℕ+) (e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (Eb : Field (Torus L) (SU N) → ℝ) (s c ℓ ℓ' q τ B : ℝ) : Prop where
  dep : ∀ Y, DependsOn (e Y) (Y : Set (Link ℤ))
  sm : ∀ Y V, ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart (e Y) Y V) 0
  empty : ∀ V, e ∅ V = 0
  eb : ∀ U, Eb U = ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), torusTerm (e Y) x U
  hs0 : 0 < s
  hs1 : s ≤ 1
  hc : 0 < c
  hℓ : 1 ≤ ℓ
  hℓ' : 0 < ℓ'
  hℓℓ : ℓ' ≤ ℓ
  hq : 1 ≤ q
  hsτ : s ≤ q * τ
  hB : 0 ≤ B
  hfam : ∀ (f : Link (Torus L)) (l : ℕ), l ≤ 6 →
    (∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), if f ∈ torusImage x Y then
      ENNReal.ofReal (Real.exp (c * sdiam Y / ℓ' ^ 2) * τ ^ l) *
        supDeriv (torusTerm (e Y) x) (torusImage x Y) l else 0) ≤ ENNReal.ofReal B

variable {L : ℕ+} {e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {Eb : Field (Torus L) (SU N) → ℝ}
  {s c ℓ ℓ' q τ B : ℝ}

theorem EHyp.tau_pos (h : EHyp L e Eb s c ℓ ℓ' q τ B) : 0 < τ := by
  have := h.hs0
  have hq := h.hq
  have := h.hsτ
  by_contra hτ
  push Not at hτ
  nlinarith

theorem EHyp.termwise (h : EHyp L e Eb s c ℓ ℓ' q τ B) (hS : Facts.SU.Stmt N) {Cm : ℝ}
    (hC : Lib.OneStep.CmProp N 6 Cm) :
    Data.TorusTermwise (torusDecompOf L e 1 s) (fun A => Eb (expField (s • A))) := by
  have hc := Lib.OneStep.coverTerms_torus L e 1 s h.dep h.sm
  have hreal := Lib.Torus.realizes_torusDecompOf e 1 s (fun A => Eb (expField (s • A)))
    (fun A => by rw [h.eb]; simp only [one_mul]) (by
      intro A
      have hle : ∀ i : Pt (Torus L) × Finset (Link ℤ),
          ENNReal.ofReal |1 * torusTerm (e i.2) i.1 (expField (s • A))| ≤
            supDeriv (torusTerm (e i.2) i.1) (torusImage i.1 i.2) 0 := by
        intro i
        rw [one_mul]
        exact Lib.OneStep.abs_le_supDeriv_zero _ _ _
      exact ne_top_of_le_ne_top (Lib.OneStep.E_fin e h.empty h.tau_pos h.hc.le h.hfam (le_of_lt (by norm_num)))
        (ENNReal.tsum_le_tsum hle))
  exact (Lib.OneStep.CoverTerms.torusTermwise hc) hS hC h.hs0 (h.hs1.trans one_le_two) _ hreal
    (fun l hl => Lib.OneStep.E_fin e h.empty h.tau_pos h.hc.le h.hfam hl)

theorem dirDerivSup_le_tsum {R : Type} [CommRing R] [DecidableEq R] {d : Decomp R N}
    {f : Field R (Lie N) → ℝ} {k : ℕ}
    (htw : ∀ (A : Field R (Lie N)) (es : Fin k → Link R) (Xs : Fin k → Lie N),
      d.FormalDeriv A es Xs (dirDeriv f A es Xs))
    (A : Field R (Lie N)) (es : Fin k → Link R) :
    dirDerivSup f A es ≤ ∑' i, dirDerivSup (d.term i) A es := by
  refine iSup₂_le fun Xs hXs => ?_
  rw [← enorm_eq_nnnorm]
  exact Lib.OneStep.enorm_le_tsum_of_formal d A es Xs hXs (htw A es Xs)

/-- The constant of the bound of `‖𝓡‖_D` and of (e.everyfield) for the term of order `j + 1`. -/
def CE (c Cm q D : ℝ) (j : ℕ) : ℝ :=
  Lib.OneStep.Mconst 1 Cm j * ((2 * (D + 4 * (j : ℝ)) / c) ^ (D + 4 * (j : ℝ)) * Real.exp (c / 2)) * q ^ 6 * 6

def CEtot (c Cm q D : ℝ) : ℝ := ∑ j ∈ Finset.range 6, |CE c Cm q D j|

theorem CE_le_tot (c Cm q D : ℝ) {j : ℕ} (hj : j < 6) : CE c Cm q D j ≤ CEtot c Cm q D :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |CE c Cm q D j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hj))

theorem CEtot_nonneg (c Cm q D : ℝ) : 0 ≤ CEtot c Cm q D :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem EHyp.normD_le (h : EHyp L e Eb s c ℓ ℓ' q τ B) (hS : Facts.SU.Stmt N) {Cm : ℝ}
    (hC : Lib.OneStep.CmProp N 6 Cm) (β D : ℝ) (hD : 0 ≤ D) :
    normD (fun A : Field (Torus L) (Lie N) => Eb (expField (s • A))) β D ≤
      ENNReal.ofReal (CEtot c Cm q D * ℓ ^ (2 * D + 16) * B) := by
  classical
  have htw := h.termwise hS hC
  unfold normD normDOf
  refine iSup₂_le fun j hj => iSup₂_le fun A _ => iSup_le fun e₁ => ?_
  have hj3 : j < 3 := Finset.mem_range.1 hj
  have hℓ0 : 0 < ℓ := by linarith [h.hℓ]
  calc _ ≤ ∑' es : Fin j → Link (Torus L),
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) : ℝ)) ^ D) *
          ∑' i, (if True then dirDerivSup ((torusDecompOf L e 1 s).term i) A
            (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) else 0) := by
        refine ENNReal.tsum_le_tsum fun es => mul_le_mul' le_rfl ?_
        refine (dirDerivSup_le_tsum (d := torusDecompOf L e 1 s)
          (fun A es Xs => (htw.2.2.2 (j + 1) (by omega) (by omega) A es Xs).2) A _).trans
          (le_of_eq ?_)
        simp
    _ ≤ _ := E_sum_le e s hS hC h.dep h.sm h.hs0 h.hs1 h.hc h.hℓ h.hℓ' h.hℓℓ h.hq h.hsτ h.hfam
          (j := j) (by omega) D hD A e₁ 0 le_rfl (fun _ => True) (fun i _ => Nat.cast_nonneg _)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hj2 : (j : ℝ) ≤ 2 := by exact_mod_cast (by omega : j ≤ 2)
        have hp : ℓ ^ (2 * (D + 4 * (j : ℝ))) ≤ ℓ ^ (2 * D + 16) :=
          Real.rpow_le_rpow_of_exponent_le h.hℓ (by linarith)
        have hCE := CE_le_tot c Cm q D (j := j) (by omega)
        have e1 : Lib.OneStep.Mconst 1 Cm j * ((2 * (D + 4 * (j : ℝ)) / c) ^ (D + 4 * (j : ℝ)) *
            Real.exp (c / 2)) * ℓ ^ (2 * (D + 4 * (j : ℝ))) * Real.exp (-(c * 0) / (2 * ℓ ^ 2)) *
              q ^ 6 * (6 * B) = CE c Cm q D j * ℓ ^ (2 * (D + 4 * (j : ℝ))) * B := by
          unfold CE
          simp only [mul_zero, neg_zero, zero_div, Real.exp_zero]
          ring
        rw [e1]
        have hlp : 0 ≤ ℓ ^ (2 * (D + 4 * (j : ℝ))) := by positivity
        calc CE c Cm q D j * ℓ ^ (2 * (D + 4 * (j : ℝ))) * B
            ≤ CEtot c Cm q D * ℓ ^ (2 * (D + 4 * (j : ℝ))) * B :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE hlp) h.hB
          _ ≤ CEtot c Cm q D * ℓ ^ (2 * D + 16) * B :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (CEtot_nonneg _ _ _ _)) h.hB

/-- (e.everyfield) for the terms of `Ē`: `c' = c/2`. -/
theorem EHyp.every (h : EHyp L e Eb s c ℓ ℓ' q τ B) (hS : Facts.SU.Stmt N) {Cm : ℝ}
    (hC : Lib.OneStep.CmProp N 6 Cm) (β : ℝ) (hβ : 3 ≤ β) (hℓβ : ℓ = Real.log β)
    (A : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (R' : ℝ) (hR : 0 ≤ R') {j : ℕ} (hj : j < 6) :
    everyFieldSum (torusDecompOf L e 1 s) A e₁ R' j ≤
      ENNReal.ofReal (CEtot c Cm q 0 * B * β ^ (40 : ℝ) *
        Real.exp (-((c / 2) * R') / (1 + Real.log β ^ 2))) := by
  classical
  have hc := Lib.OneStep.coverTerms_torus L e 1 s h.dep h.sm
  have hℓ0 : 0 < ℓ := by linarith [h.hℓ]
  set P : Pt (Torus L) × Finset (Link ℤ) → Prop := fun i => e₁ ∈ (torusDecompOf L e 1 s).supp i ∧
    ∃ f ∈ (torusDecompOf L e 1 s).supp i, R' ≤ (ldist e₁ f : ℝ) with hP
  rw [Lib.Series.everyFieldSum_eq (torusDecompOf L e 1 s) A e₁ R' j P (fun i => Iff.rfl)]
  have hsupp : ∀ i : Pt (Torus L) × Finset (Link ℤ), (torusDecompOf L e 1 s).supp i = torusImage i.1 i.2 :=
    hc.supp
  refine (E_sum_le e s hS hC h.dep h.sm h.hs0 h.hs1 h.hc h.hℓ h.hℓ' h.hℓℓ h.hq h.hsτ h.hfam
    (j := j) (by omega) 0 le_rfl A e₁ R' hR P (fun i hi => ?_)).trans ?_
  · obtain ⟨he, f, hf, hRf⟩ := hi
    rw [hsupp] at he hf
    exact hRf.trans ((Nat.cast_le.2 (Lib.Torus.ldist_le_sdiam he hf)).trans
      (Nat.cast_le.2 (Lib.Graphs.sdiam_torusImage_le i.1 i.2)))
  · refine ENNReal.ofReal_le_ofReal ?_
    have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
    have hp : ℓ ^ (2 * (0 + 4 * (j : ℝ))) ≤ ℓ ^ (40 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h.hℓ (by linarith)
    have hlβ : ℓ ^ (40 : ℝ) ≤ β ^ (40 : ℝ) := by
      refine Real.rpow_le_rpow hℓ0.le ?_ (by norm_num)
      rw [hℓβ]; exact Real.log_le_self (by linarith)
    have hCE := CE_le_tot c Cm q 0 (j := j) hj
    have hlp : 0 ≤ ℓ ^ (2 * (0 + 4 * (j : ℝ))) := by positivity
    have hex : Real.exp (-(c * R') / (2 * ℓ ^ 2)) ≤ Real.exp (-((c / 2) * R') / (1 + Real.log β ^ 2)) := by
      apply Real.exp_le_exp.2
      rw [← hℓβ]
      have h1 : 0 ≤ c * R' := mul_nonneg h.hc.le hR
      have h2 : (c / 2) * R' / (1 + ℓ ^ 2) ≤ (c * R') / (2 * ℓ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ℓ]
      have e2 : -(c * R') / (2 * ℓ ^ 2) = -((c * R') / (2 * ℓ ^ 2)) := by ring
      have e3 : -((c / 2) * R') / (1 + ℓ ^ 2) = -((c / 2) * R' / (1 + ℓ ^ 2)) := by ring
      rw [e2, e3]
      linarith
    have e1 : Lib.OneStep.Mconst 1 Cm j * ((2 * (0 + 4 * (j : ℝ)) / c) ^ (0 + 4 * (j : ℝ)) *
        Real.exp (c / 2)) * ℓ ^ (2 * (0 + 4 * (j : ℝ))) * Real.exp (-(c * R') / (2 * ℓ ^ 2)) *
          q ^ 6 * (6 * B) = CE c Cm q 0 j * ℓ ^ (2 * (0 + 4 * (j : ℝ))) *
            Real.exp (-(c * R') / (2 * ℓ ^ 2)) * B := by
      unfold CE
      ring
    rw [e1]
    have hexp0 : 0 ≤ Real.exp (-(c * R') / (2 * ℓ ^ 2)) := (Real.exp_pos _).le
    have hexp1 : 0 ≤ Real.exp (-((c / 2) * R') / (1 + Real.log β ^ 2)) := (Real.exp_pos _).le
    have hβl : 0 ≤ β ^ (40 : ℝ) := by positivity
    have h1 : CE c Cm q 0 j * ℓ ^ (2 * (0 + 4 * (j : ℝ))) ≤ CEtot c Cm q 0 * β ^ (40 : ℝ) :=
      mul_le_mul hCE (hp.trans hlβ) hlp (CEtot_nonneg _ _ _ _)
    have h2 : CE c Cm q 0 j * ℓ ^ (2 * (0 + 4 * (j : ℝ))) * Real.exp (-(c * R') / (2 * ℓ ^ 2)) ≤
        CEtot c Cm q 0 * β ^ (40 : ℝ) * Real.exp (-((c / 2) * R') / (1 + Real.log β ^ 2)) :=
      mul_le_mul h1 hex hexp0 (mul_nonneg (CEtot_nonneg _ _ _ _) hβl)
    calc _ ≤ CEtot c Cm q 0 * β ^ (40 : ℝ) * Real.exp (-((c / 2) * R') / (1 + Real.log β ^ 2)) * B :=
          mul_le_mul_of_nonneg_right h2 h.hB
      _ = _ := by ring

end YMFlow.M1.Data
