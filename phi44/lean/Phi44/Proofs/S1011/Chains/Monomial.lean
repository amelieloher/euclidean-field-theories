module

public import Phi44.Proofs.S1011.Chains.Connected
import Phi44.Proofs.S1011.Chains.SiteFactors
import Phi44.Proofs.S7b.Calc.Parameter

/-! Connected cumulants of a coordinate monomial and two additional factors
in Lemma 11.1(iii), paper lines 3517–3523. -/

open Finset MeasureTheory Real
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

public theorem chains_coordinate_exp_growth {X : Type*} [Fintype X] (x : X) :
    HasExpGrowth (fun φ : X → ℝ => φ x) := by
  refine ⟨continuous_apply x, 1, 1, fun φ => ?_⟩
  simp only [one_mul, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm φ x).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

/-- The nonzero-degree monomial estimate with one scalar factor and a third
factor that is either scalar or an observation. -/
public theorem chains_monomial_envelope (hLS : LeonovShiryaev.Stmt)
    {Y : Type} [Fintype Y] {V : TorusField (b * n) → ℝ} {c r C L : ℝ}
    (hb : Odd b) (hc : 0 < c) (hC : 0 < C) (hL : 0 ≤ L)
    (hProb : ∀ p : TorusField n, IsProbabilityMeasure (conditionalLaw b V p))
    (hExp : ∀ (p : TorusField n) (a : ℝ),
      Integrable (fun φ => exp (a * ‖φ‖)) (conditionalLaw b V p))
    (hEst : ∀ l k : ℕ, 1 ≤ l → l ≤ 6 → 1 ≤ k → k ≤ 5 →
      ∀ (n' : Fin l → ℕ) (e : (Σ j, Fin (n' j)) ≃ Fin k) (s : Fin l → ℝ)
      (F : (j : Fin l) → TorusField (b * n) → (Fin (n' j) → TorusSite (b * n)) → ℝ)
      (A : Fin k → Matrix (TorusSite (b * n)) (TorusSite n) ℝ),
      (∀ j, IsLocalFactor r 1 (s j) 1 (F j)) →
      (∀ i x y, |A i x y| ≤ exp (-c * torusDist x (scaleSite b y) / b)) →
      ∀ (p : TorusField n) (y : Fin k → TorusSite n),
      |jointCumulant (conditionalLaw b V p) (contractedFactor e A y F)| ≤
        C * (∏ j, s j) * envGrowth (cumulantRate c l k) 1 y p)
    {d : ℕ} (hd : d ≤ 4) (xs : Fin d → TorusSite (b * n))
    (H₁ : TorusField (b * n) → ℝ) (H₂ : Y → TorusField (b * n) → ℝ)
    (hGrowth₁ : HasExpGrowth H₁) (hGrowth₂ : ∀ y, HasExpGrowth (H₂ y))
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hH₁ : IsLocalFactor r 1 a₁ (1 : TorusField (b * n))
      (fun φ (_ : Fin 0 → TorusSite (b * n)) => H₁ φ))
    (observe : Bool) (O : Matrix (TorusSite (b * n)) (TorusSite n) ℝ) (z : Y → TorusSite n)
    (hO : observe → ∀ v u, |O v u| ≤ exp (-c * torusDist v (scaleSite b u) / b))
    (hObs : observe → ∀ y φ, H₂ y φ = a₂ * ∑ v, φ v * O v (z y))
    (hH₂ : ¬observe → ∀ y, IsLocalFactor r 1 a₂ (1 : TorusField (b * n))
      (fun φ (_ : Fin 0 → TorusSite (b * n)) => H₂ y φ))
    (hLsum : (¬observe → (Fintype.card Y : ℝ) ≤ L) ∧
      (observe → ∀ x, ∑ y, exp (-(c / 144 / 4) * torusDist x (z y)) ≤ L)) :
    let M := max 1 (coerciveExpMass (c / 144 / 4))
    let C' := max 1 (C * coerciveExpMass (c / 144 / 4))
    ∃ f : Y → TorusSite n → ℝ, (∀ y u, 0 ≤ f y u) ∧
      (∑ y, ∑ u, f y u) ≤ chainsPartitionCount * (C' ^ 4 * (4 * M ^ 4) * L) ∧
      ∀ y p, |jointCumulant (conditionalLaw b V p)
          ![(fun φ => ∏ i, φ (xs i)), H₁, H₂ y]| ≤
        (exp (4 * c) * a₁ * a₂) * ∑ u, f y u * exp (4 * |p u|) := by
  classical
  let β : Fin (d + 2) → Fin 3 := Fin.addCases (fun _ => 0) Fin.succ
  let G (y : Y) : Fin (d + 2) → TorusField (b * n) → ℝ :=
    Fin.append (fun j φ => φ (xs j)) ![H₁, H₂ y]
  let s : Fin (d + 2) → ℝ := Fin.append (fun _ => exp c) ![a₁, a₂]
  let indexed : Fin (d + 2) → Bool := Fin.append (fun _ => true) ![false, observe]
  let A : Fin (d + 2) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ :=
    Fin.append (fun j => chainsSiteMatrix hb c (xs j)) ![0, O]
  let anchor : Fin (d + 2) → TorusSite n :=
    Fin.append (fun j => chainsCentre hb (xs j)) (fun _ => 0)
  let loc (y : Y) : Fin (d + 2) → TorusSite n :=
    Fin.append (fun j => chainsCentre hb (xs j)) ![0, z y]
  let marked : Option (Fin (d + 2)) := if observe then some (Fin.natAdd d (1 : Fin 2)) else none
  have hβ (i j) : β i = β j → β i ≠ 0 → i = j := by
    induction i using Fin.addCases with
    | left i => simp [β]
    | right i =>
      induction j using Fin.addCases with
      | left j => simp [β]
      | right j => simp [β]
  have hβc : (univ.filter (fun j => β j = 0)).card ≤ 4 := by
    have hh : (univ.filter (fun j => β j = 0)).card = d := by
      rw [show (univ.filter (fun j => β j = 0)).card =
          ∑ i : Fin (d + 2), if β i = 0 then 1 else 0 by simp, Fin.sum_univ_add]
      simp [β, Fin.succ_ne_zero]
    rw [hh]
    exact hd
  have hind : (univ.filter (fun j => indexed j)).card ≤ 5 := by
    rw [show (univ.filter (fun j => indexed j)).card =
        ∑ i : Fin (d + 2), if indexed i then 1 else 0 by simp]
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    by_cases h : observe
    · simpa [indexed, h] using (show d + 1 ≤ 5 by omega)
    · simpa [indexed, h] using (show d ≤ 5 by omega)
  have hGrowth (y i) : HasExpGrowth (G y i) := by
    induction i using Fin.addCases with
    | left j => simpa only [G, Fin.append_left] using chains_coordinate_exp_growth (xs j)
    | right j =>
      fin_cases j
      · simpa [G] using hGrowth₁
      · simpa [G] using hGrowth₂ y
  have hs (i) : 0 ≤ s i := by
    induction i using Fin.addCases with
    | left _ => simpa only [s, Fin.append_left] using exp_nonneg c
    | right j =>
      fin_cases j
      · simpa [s] using ha₁
      · simpa [s] using ha₂
  have hA (j) (hj : indexed j) (v u) : |A j v u| ≤ exp (-c * torusDist v (scaleSite b u) / b) := by
    induction j using Fin.addCases with
    | left j => simpa only [A, Fin.append_left] using chains_siteMatrix_bound hb hc.le (xs j) v u
    | right j =>
      fin_cases j
      · simp [indexed] at hj
      · simpa [A] using hO (by simpa [indexed] using hj) v u
  have hField (j) (hj : indexed j) (y φ) : G y j φ = s j * ∑ x, φ x * A j x (loc y j) := by
    induction j using Fin.addCases with
    | left j => simpa only [G, s, A, loc, Fin.append_left] using chains_siteMatrix_contract hb c (xs j) φ
    | right j =>
      fin_cases j
      · simp [indexed] at hj
      · simpa [G, s, A, loc] using hObs (by simpa [indexed] using hj) y φ
  have hScalar (j) (hj : ¬indexed j) (y) :
      IsLocalFactor r 1 (s j) (1 : TorusField (b * n)) (fun φ (_ : Fin 0 → TorusSite (b * n)) => G y j φ) := by
    induction j using Fin.addCases with
    | left _ => simp [indexed] at hj
    | right j =>
      fin_cases j
      · simpa [s, G] using hH₁
      · simpa [s, G] using hH₂ (by simpa [indexed] using hj) y
  have hAnchor (j) (hj : β j = 0) : indexed j ∧ ∀ y, loc y j = anchor j := by
    induction j using Fin.addCases with
    | left _ => simp [indexed, loc, anchor]
    | right j => simp [β] at hj
  have hMark (j) (hj : marked = some j) : indexed j ∧ ∀ y, loc y j = z y := by
    by_cases h : observe
    · have he : Fin.natAdd d (1 : Fin 2) = j := Option.some.inj (by
        simpa only [marked, ite_eq_left h] using hj)
      subst j
      simp [indexed, loc, h]
    · simp [marked, h] at hj
  have hLM : (marked = none → (Fintype.card Y : ℝ) ≤ L) ∧
      (∀ j, marked = some j → ∀ x, ∑ y, exp (-(c / 144 / 4) * torusDist x (z y)) ≤ L) := by
    constructor
    · intro h
      exact hLsum.1 (fun h' => by simp [marked, h'] at h)
    · intro j hj
      by_cases h : observe
      · exact hLsum.2 h
      · simp [marked, h] at hj
  obtain ⟨f, hf, hfmass, hbound⟩ := chains_connected_envelope hLS (by omega : d + 2 ≤ 6)
    hc hC hL β hβ hβc hProb hExp hEst G hGrowth s hs indexed hind A loc hA hField hScalar
    anchor hAnchor marked z hMark hLM
  refine ⟨f, hf, hfmass, ?_⟩
  intro y p
  have he : (fun j : Fin 3 => fun φ => ∏ i ∈ univ.filter (fun i => β i = j), G y i φ) =
      ![(fun φ => ∏ i, φ (xs i)), H₁, H₂ y] := by
    funext j φ
    rw [prod_filter, Fin.prod_univ_add, Fin.prod_univ_two]
    fin_cases j <;> simp [β, G, Fin.succ]
  rw [← he]
  refine (hbound y p).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun u _ => mul_nonneg (hf y u) (exp_nonneg _)))
  rw [Fin.prod_univ_add, Fin.prod_univ_two]
  simp only [s, Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one,
    prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hc.le))
    (mul_nonneg ha₁ ha₂)

end Phi44.Proofs
