module

public import SigmaModel.Proofs.Step.Long.Cutoff
public import SigmaModel.Proofs.Step.OrbitDomination.Masked
public import SigmaModel.Proofs.Step.OrbitDomination.Chart

/-! Product of the radial, angle and graph cutoffs for MovedLong (L1820–L1823). -/

public section

namespace SigmaModel.MovedLongAux

open OrbitDomination Filter
open scoped Matrix Topology

/-- Three products of bounded cutoff jets share a polynomial bound in their counts. -/
theorem triple_cutoff_product {D I J : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype I] (a : D) (E : Finset J) (rad att : I → D → ℝ) (gr : J → D → ℝ)
    (L S : ℝ) (hL : 1 ≤ L) (hS : 1 + (Fintype.card I : ℝ) ≤ S)
    (hE : 1 + (E.card : ℝ) ≤ S)
    (hrad : ∀ i, ContDiffAt ℝ 8 (rad i) a ∧
      ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (rad i) a‖ ≤ L ^ j)
    (hatt : ∀ i, ContDiffAt ℝ 8 (att i) a ∧
      ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (att i) a‖ ≤ L ^ j)
    (hgr : ∀ e ∈ E, ContDiffAt ℝ 8 (gr e) a ∧
      ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (gr e) a‖ ≤ L ^ j) :
    LiftFlatScore.JetAt 8 (fun z => (∏ i, rad i z) * (∏ i, att i z) * ∏ e ∈ E, gr e z)
      a (256 ^ 2 * (S * L) ^ 24) := by
  classical
  have hmono (k : ℕ) (hk : 1 + (k : ℝ) ≤ S) :
      ((1 + (k : ℝ)) * L) ^ 8 ≤ (S * L) ^ 8 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hL)) _
  have h₁ := cutoff_product Finset.univ rad L hL (fun i _ => (hrad i).1)
    (fun i _ => (hrad i).2)
  have h₂ := cutoff_product Finset.univ att L hL (fun i _ => (hatt i).1)
    (fun i _ => (hatt i).2)
  have h₃ := cutoff_product E gr L hL (fun e he => (hgr e he).1)
    (fun e he => (hgr e he).2)
  have h₁' := h₁.mono (by simpa only [Finset.card_univ] using hmono _ hS)
  have h₂' := h₂.mono (by simpa only [Finset.card_univ] using hmono _ hS)
  have h₃' := h₃.mono (hmono _ hE)
  refine ((h₁'.mul h₂').mul h₃').mono (le_of_eq ?_)
  ring

private theorem mask_product_eq {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G]
    [AddCommGroup G'] {n : ℕ} (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G)
    (E : Finset (EdgeOf G)) (V : Config G' n) (q : Config G n)
    (w : angleSites X x Q → Amb n) :
    radialMask X x Q w * X.att ⟨X.regionOf x Q, ∅, V, q⟩ (X.placeOf x Q) *
      X.graphMask ⟨X.regionOf x Q, ∅, V, q⟩ E =
      (∏ y : angleSites X x Q, Bg.descendingCutoff (1 / 16) (1 / 9) (‖w y‖ ^ 2)) *
      (∏ y : angleSites X x Q, X.cutB (X.turnSq V q y)) *
      ∏ e ∈ E, Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2) (‖X.T.diff q e‖ ^ 2) := by
  classical
  have hat : X.att ⟨X.regionOf x Q, ∅, V, q⟩ (X.placeOf x Q) =
      ∏ y : angleSites X x Q, X.cutB (X.turnSq V q y) := by
    change ∏ y ∈ angleSites X x Q, X.cutB (X.turnSq V q y) = _
    rw [← Finset.prod_coe_sort (angleSites X x Q)]
  unfold radialMask
  rw [hat, graphMask_empty]

/-- The three finite products have a polynomial bound even for arbitrarily many cutoffs.
The exponent is absolute; no factor depending exponentially on the cardinality is used. -/
theorem mask_path_budget : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (V : D → Config G' n) (q : D → Config G n) (w : D → angleSites X x Q → Amb n)
      (a : D) (R : ℝ),
      0 < X.u → X.u ≤ 1 / 4 → 1 ≤ X.Kc → 1 ≤ R →
      (∀ y ∈ X.T.sites E, LiftFlatScore.JetAt 8 (fun z => (q z y : Amb n)) a R) →
      (∀ y : angleSites X x Q,
        LiftFlatScore.JetAt 8 (fun z => (q z y : Amb n)) a R ∧
        LiftFlatScore.JetAt 8 (fun z => (X.parent (V z) y : Amb n)) a R ∧
        LiftFlatScore.JetAt 8 (fun z => w z y) a R) →
      let mask := fun z => radialMask X x Q (w z) *
        X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q) *
        X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E
      let S := 1 + ((angleSites X x Q).card : ℝ) + E.card
      let t := X.u ^ 2 / 4
      LiftFlatScore.JetAt 8 mask a (C * S ^ 24 * t⁻¹ ^ 192 * R ^ 384) ∧
        (¬ (∀ e ∈ E, ‖X.T.diff (q a) e‖ < 4 * X.u) → mask =ᶠ[𝓝 a] fun _ => 0) := by
  classical
  obtain ⟨C, hC, hcut⟩ := cutoff_budget
  let B := C * (1024 : ℝ) ^ 8
  refine ⟨256 ^ 2 * B ^ 24, ?_, ?_⟩
  · have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB)
  intro 𝕜 G G' D _ _ _ _ _ n X x Q E V q w a R hu hu' hK hR hq hw mask S t
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by dsimp [t]; nlinarith
  let L := B * t⁻¹ ^ 8 * R ^ 16
  have hL : 1 ≤ L := by
    have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (by norm_num)
    have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht₁
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hti)) (one_le_pow₀ hR)
  have hcut' (f : D → ℝ) (hf : LiftFlatScore.JetAt 8 f a (1024 * R ^ 2))
      (l h : ℝ) (hh : t ≤ h - l) :
      ContDiffAt ℝ 8 (fun z => Bg.descendingCutoff l h (f z)) a ∧
        ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun z => Bg.descendingCutoff l h (f z)) a‖ ≤ L ^ j := by
    have hmax : max 1 (1024 * R ^ 2) = 1024 * R ^ 2 := by
      apply max_eq_right
      nlinarith [one_le_pow₀ (n := 2) hR]
    have hh' := hcut ht ht₁ hh hf
    rw [hmax] at hh'
    have he : C * t⁻¹ ^ 8 * (1024 * R ^ 2) ^ 8 = L := by
      dsimp [L, B]
      ring
    simpa only [he] using hh'
  have hnorm {f : D → Amb n} (hf : LiftFlatScore.JetAt 8 f a (2 * R)) :
      LiftFlatScore.JetAt 8 (fun z => ‖f z‖ ^ 2) a (1024 * R ^ 2) := by
    have h := hf.inner hf
    refine (show LiftFlatScore.JetAt 8 (fun z => ‖f z‖ ^ 2) a _ by
      simpa only [real_inner_self_eq_norm_sq] using h).mono ?_
    ring_nf
    rfl
  let rad := fun y : angleSites X x Q => fun z => Bg.descendingCutoff (1 / 16) (1 / 9)
    (‖w z y‖ ^ 2)
  have hrad (y : angleSites X x Q) :
      ContDiffAt ℝ 8 (rad y) a ∧ ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (rad y) a‖ ≤ L ^ j := by
    have h := (hw y).2.2
    exact hcut' _ (hnorm (h.mono (by linarith))) _ _
      (by dsimp [t]; nlinarith)
  let att := fun y : angleSites X x Q => fun z =>
    Bg.descendingCutoff ((2 * X.Kc * X.u) ^ 2) ((3 * X.Kc * X.u) ^ 2)
      (‖(q z y : Amb n) - X.parent (V z) y‖ ^ 2)
  have hatt (y : angleSites X x Q) :
      ContDiffAt ℝ 8 (att y) a ∧ ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (att y) a‖ ≤ L ^ j := by
    have h := (hw y).1.sub (hw y).2.1
    have h' : LiftFlatScore.JetAt 8 (fun z => (q z y : Amb n) - X.parent (V z) y) a
        (2 * R) := h.mono (le_of_eq (by ring))
    exact hcut' _ (hnorm h') _ _ (by
      dsimp [t]
      have hh : 0 ≤ (X.Kc ^ 2 - 1) * X.u ^ 2 :=
        mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hK)) (sq_nonneg _)
      nlinarith only [hh, sq_nonneg X.u])
  let gr := fun e : EdgeOf G => fun z => Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2)
    (‖X.T.diff (q z) e‖ ^ 2)
  have hgr (e : EdgeOf G) (he : e ∈ E) :
      ContDiffAt ℝ 8 (gr e) a ∧ ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (gr e) a‖ ≤ L ^ j := by
    have h₁ := hq e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
    have h₂ := hq (X.T.tip e) (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he))
    have hj : LiftFlatScore.JetAt 8 (fun z => X.T.diff (q z) e) a (2 * R) :=
      (h₂.sub h₁).mono (le_of_eq (by ring))
    exact hcut' _ (hnorm hj) _ _ (by dsimp [t]; nlinarith [sq_nonneg X.u])
  have heq : mask = fun z => (∏ y : angleSites X x Q, rad y z) *
      (∏ y : angleSites X x Q, att y z) * ∏ e ∈ E, gr e z := by
    funext z
    exact mask_product_eq X x Q E (V z) (q z) (w z)
  rw [heq]
  have hs : 1 + (Fintype.card (angleSites X x Q) : ℝ) ≤ S := by
    simp only [Fintype.card_coe]
    dsimp [S]
    linarith [Nat.cast_nonneg (α := ℝ) E.card]
  have hs' : 1 + (E.card : ℝ) ≤ S := by
    dsimp [S]
    linarith [Nat.cast_nonneg (α := ℝ) (angleSites X x Q).card]
  refine ⟨(triple_cutoff_product a E rad att gr L S hL hs hs' hrad hatt hgr).mono ?_, ?_⟩
  · apply le_of_eq
    dsimp only [L]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    generalize R ^ 384 = a₁, t⁻¹ ^ 192 = a₂, B ^ 24 = a₃, S ^ 24 = a₄,
      (256 : ℝ) ^ 2 = a₅
    ac_rfl
  · intro hbad
    push Not at hbad
    obtain ⟨e, he, hbad⟩ := hbad
    have hdist : X.u < ‖X.T.diff (q a) e‖ := by linarith
    have h₁ := hq e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
    have h₂ := hq (X.T.tip e) (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he))
    have hc : ContinuousAt (fun z => ‖X.T.diff (q z) e‖) a :=
      (h₂.smooth.sub h₁.smooth).continuousAt.norm
    filter_upwards [continuousAt_const.eventually_lt hc hdist] with z hz
    have hcutzero : gr e z = 0 := IntegrandBounded.cutoff_zero
      (by nlinarith [sq_pos_of_pos hu]) (pow_le_pow_left₀ hu.le hz.le 2)
    rw [Finset.prod_eq_zero he hcutzero, mul_zero]

end SigmaModel.MovedLongAux
